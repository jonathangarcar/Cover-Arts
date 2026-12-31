import datetime
import hashlib
import io
import json
import pathlib
import re
import subprocess
import tempfile
import threading
import unicodedata
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor

import cairosvg
import numpy as np
from PIL import Image, ImageFilter
from scipy import ndimage

SRC = "https://raw.githubusercontent.com/JMigue85/IPTV-SV/refs/heads/main/IPTVSV.m3u"
TV = "https://raw.githubusercontent.com/tv-logo/tv-logos/main/countries/"
RAIZ = "https://raw.githubusercontent.com/jonathangarcar/Cover-Arts/main/"
MINE = RAIZ + "Television/"
LAM = TV + "world-latin-america/"
AR = TV + "argentina/"
MIO = RAIZ + "landscape/"

CARPETA = pathlib.Path("landscape")
CARPETA.mkdir(exist_ok=True)

MAXIMO = 8
TIMEOUT = 8
TAM_LIENZO = 512
MAX_LOGO = 440
DIAS_SIN_USO = 7
FONDO_OSCURO = (18, 18, 22, 255)
HASH_VERSION = "|v10"

LOGOS = {
    "dsports": LAM + "dsports-lam.png",
    "dsports +": LAM + "dsports-plus-lam.png",
    "dsports 2": LAM + "dsports2-lam.png",
    "espn": LAM + "espn-lam.png",
    "espn (perú)": LAM + "espn-lam.png",
    "espn co": LAM + "espn-lam.png",
    "espn premium": LAM + "espn-premium-lam.png",
    "fox sports": AR + "fox-sports-ar.png",
    "fox sports 2": AR + "fox-sports-2-ar.png",
    "fox sports 3": AR + "fox-sports-3-ar.png",
    "sky sports f1": TV + "united-kingdom/sky-sports-f1-uk.png",
    "movistar deportes": MINE + "MOVISTAR_DEPORTES_LOGOTV.png",
    "win sports": MINE + "WIN_SPORTS_LOGOTV.png",
    "win+": MINE + "WIN_SPORTS%2B_LOGOTV.png",
    **{f"espn {n}": LAM + f"espn-{n}-lam.png" for n in range(2, 8)},
    **{f"espn{n}": LAM + f"espn-{n}-lam.png" for n in range(2, 8)},
}

# Canales con logo fijo de tv-logos: no compiten con otras fuentes
_HISTORY = LAM + "history-channel-lam.png"
_H2 = LAM + "history-channel-2-lam.png"
_ID = AR + "id-investigation-discovery-ar.png"
_NATGEO = LAM + "national-geographic-lam.png"
FIJOS = {
    "h2": _H2,
    "history2": _H2,
    "history": _HISTORY,
    "historychannel": _HISTORY,
    "discoveryid": _ID,
    "investigationdiscovery": _ID,
    "natgeo": _NATGEO,
    "natgeohd": _NATGEO,
    "nationalgeographic": _NATGEO,
}

PAISES = {
    "Argentina": "argentina",
    "Bolivia": "bolivia",
    "Chile": "chile",
    "Colombia": "colombia",
    "Costa Rica": "costa-rica",
    "España": "spain",
    "México": "mexico",
    "Perú": "peru",
}
PRIORIDAD = [
    "argentina",
    "world-latin-america",
    "mexico",
    "colombia",
    "spain",
    "united-states",
    "international",
]
CODIGOS = {
    "argentina": "ar",
    "bolivia": "bo",
    "chile": "cl",
    "colombia": "co",
    "costa-rica": "cr",
    "spain": "es",
    "mexico": "mx",
    "peru": "pe",
    "world-latin-america": "lam",
    "united-states": "us",
    "international": "int",
}

RE_OPC = re.compile(r"(?i)[\[(]\s*opc[^\])]*[\])]")
RE_BRACKETS = re.compile(r"\[[^\]]*\]")
RE_PARENS = re.compile(r"\([^)]*\)")
RE_NACIONAL = re.compile(r"(?i)\(nacional\)")
RE_CALIDAD = re.compile(r"(?i)\b(fhd|hd|sd)\b")
RE_GROUP = re.compile(r'group-title="([^"]*)"')
RE_TVG_LOGO = re.compile(r'\s*tvg-logo="[^"]*"')
RE_TVG_LOGO_URL = re.compile(r'tvg-logo="(http[^"]+)"')
RE_TVG_ID = re.compile(r'tvg-id="([^"]*)"')
RE_TVG_ID_NAME = re.compile(r'\s*tvg-(id|name)="[^"]*"')
RE_NON_ALNUM = re.compile(r"[^a-z0-9]")

_LOCK = threading.Lock()
_FALLIDAS = set()
_VERSIONES = {}  # url de tv-logos -> hash del archivo en git
_STATS = {"cache": 0, "nuevos": 0, "fallback": 0, "omitidas_fallidas": 0}


def normalizar_ascii(s):
    return unicodedata.normalize("NFKD", s.lower()).encode("ascii", "ignore").decode()


def clave(nombre):
    s = RE_OPC.sub("", nombre.lower())
    s = RE_CALIDAD.sub("", s)
    return " ".join(s.split())


def slug(s):
    s = normalizar_ascii(s.replace("&", " and ").replace("+", " plus "))
    s = RE_BRACKETS.sub("", s)
    s = RE_PARENS.sub("", s)
    s = RE_CALIDAD.sub("", s)
    return RE_NON_ALNUM.sub("", s)


def indice():
    idx = {}
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(
            [
                "git",
                "clone",
                "-q",
                "--depth",
                "1",
                "--filter=blob:none",
                "--no-checkout",
                "https://github.com/tv-logo/tv-logos",
                tmp,
            ],
            check=True,
        )
        rutas = subprocess.run(
            ["git", "-C", tmp, "ls-tree", "-r", "HEAD", "countries"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout.splitlines()

    for fila in rutas:
        meta, r = fila.split("\t", 1)
        _VERSIONES[TV + r.removeprefix("countries/")] = meta.split()[2]
        partes = r.split("/")
        if len(partes) == 3 and partes[1] in CODIGOS and r.endswith(".png"):
            pais = partes[1]
            base = partes[2][:-4].removesuffix("-" + CODIGOS[pais])
            idx.setdefault(slug(base), {})[pais] = f"{TV}{pais}/{partes[2]}"
    return idx


def logo_telemundo(nombre):
    """Logo de tv-logos para Telemundo. Deportes se deja como esta."""
    s = slug(nombre)
    if not s.startswith("telemundo") or s.startswith("telemundodeportes"):
        return None
    if "internacional" in nombre.lower():
        return AR + "telemundo-international-ar.png"
    if "puertorico" in s:
        return TV + "united-states/us-local/telemundo/telemundo-puerto-rico-wkaq-tv-us-pr.png"
    return TV + "united-states/telemundo-us.png"


def es_espn_numerado(s, c):
    return bool(re.fullmatch(r"espn[2-7]", s)) or bool(re.fullmatch(r"espn\s*[2-7]", c))


def buscar_candidatos(idx, nombre, grupo, mios, fox=None, m_orig=None):
    """
    Orden de preferencia (se usa el primero que cargue):
    1) Casos explicitos de LOGOS   2) Television/
    3) tv-logos world-latin-america   4) resto de tv-logos   5) logo original
    """
    s = slug(nombre)
    c = clave(nombre)
    opciones = idx.get(s, {})
    candidatos = []

    if c in LOGOS:
        candidatos.append(LOGOS[c])
    if s in mios and not es_espn_numerado(s, c):
        candidatos.append(mios[s])

    for pais in ["world-latin-america", PAISES.get(grupo)] + PRIORIDAD:
        if pais in opciones:
            candidatos.append(opciones[pais])
    if fox:
        candidatos.append(fox)
    candidatos.extend(opciones.values())

    if m_orig:
        candidatos.append(m_orig)
    return list(dict.fromkeys(candidatos))


def descargar_bytes(url):
    if url.startswith(MINE):
        ruta = pathlib.Path(urllib.parse.unquote(url[len(RAIZ):]))
        datos = ruta.read_bytes()
    else:
        pedido = urllib.request.Request(url, headers={"User-Agent": "Cover-Arts/1.0"})
        with urllib.request.urlopen(pedido, timeout=TIMEOUT) as resp:
            datos = resp.read()
    if not datos:
        raise ValueError("Respuesta vacía")
    return datos


def quitar_fondo(logo):
    """Vuelve transparente el fondo que toca los bordes, con contorno suave."""
    px = np.array(logo)
    if (px[..., 3] < 250).any():
        return logo
    rgb = px[..., :3].astype(int)
    esquinas = [rgb[0, 0], rgb[0, -1], rgb[-1, 0], rgb[-1, -1]]
    claro = rgb.min(axis=2)
    if all(e.min() > 190 and e.max() - e.min() < 25 for e in esquinas):
        # fondo blanco o gris claro, aunque tenga degradado
        cerca = (claro > 185) & (rgb.max(axis=2) - claro < 25)
    else:
        for c in esquinas:
            if sum(np.abs(c - o).sum() < 40 for o in esquinas) >= 3:
                break
        else:
            return logo  # imagen completa: se deja como esta
        cerca = np.sqrt(((rgb - c) ** 2).sum(axis=2)) <= 45
    zonas, _ = ndimage.label(cerca)
    borde = np.unique(np.concatenate([zonas[0], zonas[-1], zonas[:, 0], zonas[:, -1]]))
    fondo = np.isin(zonas, borde[borde > 0])
    # quita 1 px de halo y suaviza el contorno
    alfa = Image.fromarray(np.where(ndimage.binary_dilation(fondo), 0, 255).astype(np.uint8))
    px[..., 3] = np.array(alfa.filter(ImageFilter.GaussianBlur(0.7)))
    return Image.fromarray(px)


def aclarar_oscuros(logo: Image.Image) -> Image.Image:
    """
    Aclara solo logos o textos neutros muy oscuros (ej. letras negras en H2).
    No toca logos de color saturado (ESPN, UFC, Discovery ID) para evitar tonos rosados.
    """
    rgba = logo.convert("RGBA")
    px = np.asarray(rgba, dtype=np.float32).copy()
    rgb = px[..., :3]
    alpha = px[..., 3]

    visible = alpha > 15
    if not visible.any():
        return rgba

    luma = 0.2126 * rgb[..., 0] + 0.7152 * rgb[..., 1] + 0.0722 * rgb[..., 2]
    max_c = rgb.max(axis=2)
    min_c = rgb.min(axis=2)
    sat = np.where(max_c > 1, (max_c - min_c) / np.maximum(max_c, 1.0), 0.0)

    if (visible & (sat > 0.28)).sum() > visible.sum() * 0.35:
        return rgba

    mascara_vis = (alpha > 40).astype(np.uint8)
    zonas, total = ndimage.label(mascara_vis, structure=np.ones((3, 3)))

    objetivo_blanco = np.array([252.0, 252.0, 255.0], dtype=np.float32)
    factor_aclarado = np.zeros_like(luma)

    for i in range(1, total + 1):
        comp = zonas == i
        if comp.sum() < 16:
            continue
        comp_luma = luma[comp]
        comp_sat = sat[comp]

        es_placa_con_texto = (comp_luma.mean() < 85) and ((comp_luma > 175).mean() >= 0.08)
        if es_placa_con_texto:
            continue

        if comp_luma.mean() < 95 and comp_sat.mean() < 0.18:
            peso = np.clip((115.0 - luma) / 95.0, 0.0, 1.0)
            factor_aclarado = np.maximum(factor_aclarado, np.where(comp & (sat < 0.22), peso, 0.0))

    m = factor_aclarado[..., None]
    rgb_nuevo = rgb * (1.0 - m) + objetivo_blanco * m
    px[..., :3] = np.clip(rgb_nuevo, 0, 255)
    return Image.fromarray(px.astype(np.uint8), mode="RGBA")


def preparar(url):
    datos = descargar_bytes(url)
    if url.lower().endswith(".svg"):
        datos = cairosvg.svg2png(bytestring=datos, output_width=1800)
    logo = Image.open(io.BytesIO(datos)).convert("RGBA")
    logo.thumbnail((1800, 1800), Image.Resampling.LANCZOS)
    logo = quitar_fondo(logo)
    bbox = logo.getchannel("A").point(lambda a: 255 if a > 10 else 0).getbbox()
    if not bbox:
        raise ValueError("Imagen vacia")
    return logo.crop(bbox)


def nombre_cache(url):
    """El nombre cambia si cambia la fuente usada o su contenido."""
    firma = HASH_VERSION + url
    if url.startswith(MINE):
        ruta = pathlib.Path(urllib.parse.unquote(url[len(RAIZ):]))
        firma += hashlib.sha1(ruta.read_bytes()).hexdigest()
    firma += _VERSIONES.get(url, "")
    return hashlib.sha1(firma.encode()).hexdigest()[:16] + ".png"


def procesar_candidatos(candidatos):
    candidatos = [
        u for u in candidatos
        if not u.startswith(MINE) or pathlib.Path(urllib.parse.unquote(u[len(RAIZ):])).exists()
    ]
    if not candidatos:
        return None

    mejor = None
    for url in candidatos:  # estricto: gana la primera fuente preferida que cargue
        archivo = nombre_cache(url)
        destino = CARPETA / archivo
        if destino.exists():
            with _LOCK:
                _STATS["cache"] += 1
            return MIO + archivo
        with _LOCK:
            if url in _FALLIDAS:
                _STATS["omitidas_fallidas"] += 1
                continue
        try:
            mejor = preparar(url)
            break
        except Exception as e:
            print(f"No cargó {url}: {e}", flush=True)
            with _LOCK:
                _FALLIDAS.add(url)

    if mejor is None:
        with _LOCK:
            _STATS["fallback"] += 1
        return candidatos[0]

    escala = min(MAX_LOGO / mejor.width, MAX_LOGO / mejor.height)
    nuevo_tam = (max(1, round(mejor.width * escala)), max(1, round(mejor.height * escala)))
    mejor = mejor.resize(nuevo_tam, Image.Resampling.LANCZOS)
    mejor = aclarar_oscuros(mejor)
    lienzo = Image.new("RGBA", (TAM_LIENZO, TAM_LIENZO), FONDO_OSCURO)
    lienzo.alpha_composite(mejor, ((TAM_LIENZO - mejor.width) // 2, (TAM_LIENZO - mejor.height) // 2))
    lienzo.convert("RGB").quantize(256).save(destino, format="PNG", optimize=True)
    with _LOCK:
        _STATS["nuevos"] += 1
    return MIO + archivo


def clave_canal_de(linea):
    info, nombre = linea.rsplit(",", 1)
    g = RE_GROUP.search(info)
    grupo = g[1] if g else ""
    nombre = RE_BRACKETS.sub("", RE_OPC.sub("", nombre))
    if grupo in PAISES:
        nombre = RE_PARENS.sub("", nombre)
    else:
        nombre = RE_NACIONAL.sub("", nombre)
    nombre = " ".join(RE_CALIDAD.sub("", nombre).split())
    return grupo, normalizar_ascii(nombre).replace(" ", "")


def probar(bloque):
    url = bloque[-1].strip()
    cabeceras = {"User-Agent": "VLC/3.0.20 LibVLC/3.0.20"}
    for extra in bloque[1:-1]:
        m = re.match(r"#EXTVLCOPT:http-(user-agent|referrer|origin)=(.*)", extra.strip())
        if m:
            nombre = {"user-agent": "User-Agent", "referrer": "Referer", "origin": "Origin"}[m[1]]
            cabeceras[nombre] = m[2]
    try:
        pedido = urllib.request.Request(url.split("|")[0], headers=cabeceras)
        with urllib.request.urlopen(pedido, timeout=4) as r:
            inicio = r.read(2048)
        if ".m3u8" in url:
            return b"#EXTM3U" in inicio
        return bool(inicio) and b"<html" not in inicio.lower()
    except Exception:
        return False


def ordenar_opciones(lineas):
    cabecera, bloques, actual = [], [], None
    for linea in lineas:
        if linea.startswith("#EXTINF") and "," in linea:
            actual = [linea]
        elif actual is None:
            cabecera.append(linea)
        else:
            actual.append(linea)
            if linea.strip() and not linea.startswith("#"):
                bloques.append(actual)
                actual = None

    print("Probando", len(bloques), "enlaces...", flush=True)
    with ThreadPoolExecutor(max_workers=60) as pool:
        vivos = list(pool.map(probar, bloques))

    canales = {}
    for bloque, vivo in zip(bloques, vivos):
        canales.setdefault(clave_canal_de(bloque[0]), []).append((bloque, vivo))

    def version(bloque):
        nombre = bloque[0].rsplit(",", 1)[1]
        calidad = RE_CALIDAD.search(nombre)
        calidad = calidad[1].upper() if calidad else ""
        opc = re.search(r"(?i)opc\D{0,3}(\d+)", nombre)
        geo = "geo" in nombre.lower()
        return calidad, int(opc[1]) if opc else 1, geo

    def orden(par):
        calidad, opc, geo = version(par[0])
        return (not par[1], geo, {"FHD": 0, "HD": 1, "": 2, "SD": 3}.get(calidad, 2), opc)

    salida, informe = list(cabecera), [
        "# Opciones por canal",
        "",
        "El número es el orden en que aparece cada opción en la app.",
        "",
    ]
    for (grupo, _), pares in canales.items():
        pares.sort(key=orden)
        pares = [p for i, p in enumerate(pares) if i < MAXIMO or p[1]]
        titulo = RE_CALIDAD.sub("", RE_PARENS.sub("", RE_BRACKETS.sub("", pares[0][0][0].rsplit(",", 1)[1])))
        informe.append(f"## {grupo} · {' '.join(titulo.split())}")
        for i, (bloque, vivo) in enumerate(pares, 1):
            calidad, opc, geo = version(bloque)
            datos = [calidad or "sin calidad", f"opc {opc}"] + (["geo-blocked"] if geo else [])
            informe.append(f"{i}. {'✅' if vivo else '❌'} {' · '.join(datos)}")
            salida.extend(bloque)
        informe.append("")
    pathlib.Path("opciones.md").write_text("\n".join(informe), encoding="utf-8")
    print(sum(vivos), "enlaces responden de", len(bloques))
    return salida


# ---------- Orden del catalogo ----------
def _lista(texto):
    return [x.strip() for x in texto.split("|")]


DEPORTES = {"Deportes", "DSports", "FOX Sports", "Win Sports", "Movistar Deportes", "ESPN", "Sky Sports", "FIFA+"}
PREMIUM = {"Cine / Películas Premium", "Entretenimiento Premium", "FOX", "Sony Channels"}
OTROS = {
    "Cine / Películas", "Entretenimiento / Cine / Series", "FreeTV", "Canela TV", "LG Channels",
    "RUN:TIME TV", "Anime", "Doramas / Asia", "Fashion", "Tecnología", "TV Chichicasteca",
}
A_COLOMBIA = set(_lista(
    "CityTV|Caracol Internacional|RCN Mas +|RCN Nuestra Tele|RCN Novelas|Cali TV|Canal Trece|NSTV|Visión Dorada TV"
))

# Categorias en el orden en que salen. Las que no esten aqui (paises) van despues de Musica.
ORDEN_GRUPOS = _lista("Colombia|Noticias|Deportes|Cine y Entretenimiento|Documentales y Cultura|Infantiles|Música")
AL_FINAL = ["Religiosos", "Otros"]

# Canales que van primero dentro de cada categoria, en este orden
PRIMEROS = {
    "Colombia": _lista(
        "Caracol|RCN|Caracol2|RCN2|CityTV|Teleantioquia|Telemedellín|Señal Colombia|Canal Capital|"
        "Canal Institucional|Red+|Telecaribe|Telepacifico|Canal TRO|Telecafé|Canal Trece|Teleislas|"
        "Caracol Internacional|RCN Nuestra Tele|RCN Novelas|RCN Mas +"
    ),
    "Noticias": _lista(
        "Caracol|RCN|CNN en Español|Telemundo|Telemundo Noticias Ahora|DW Español|24h|N+|N+ Foro|"
        "T13 En Vivo|RPP TV|Canal 26"
    ),
    "Deportes": _lista(
        "Win Sports|Win+|ESPN|ESPN CO|ESPN 2|ESPN 3|ESPN 4|ESPN 5|ESPN 6|ESPN 7|ESPN Premium|"
        "DSports|DSports 2|DSports Plus|FOX Sports|FOX Sports 2|FOX Sports 3|Movistar Deportes|"
        "Sky Sports F1|Sky Sports LaLiga|TNT Sports|TNT Sports Premium|TyC Sports|TUDN|beIN Sports|"
        "DAZN|DAZN F1|DAZN La Liga|Telemundo Deportes Ahora"
    ),
    "Cine y Entretenimiento": _lista(
        "HBO|HBO2|HBO Plus|HBO Family|HBO Signature|HBO MUNDI|HBO POP|HBO Xtreme|TNT|Warner Channel|"
        "STAR Channel|FX|FOX|Universal TV|Studio Universal|Cinemax|Cinecanal|Space|Sony|Cine Sony|"
        "Sony Movies|AXN|AMC|Comedy Central|Univision|Telemundo"
    ),
    "Documentales y Cultura": _lista(
        "History Channel|H2|Nat Geo|Discovery Channel|Animal Planet|Discovery Science|Discovery Turbo|"
        "Discovery World|Discovery Theater|A&E|Discovery ID|Discovery Home & Health|TLC|E! Entertainment|Film & Arts"
    ),
    "Infantiles": _lista(
        "Cartoon Network|Nickelodeon|Disney Channel|Disney Jr|Discovery Kids|Nick JR|Cartoonito|Tooncast|"
        "Dreamswork|JETIX|Baby TV|BabyFirst"
    ),
}

# Canales que se repiten en Noticias ademas de su categoria: (grupo original, nombre)
EN_NOTICIAS = {
    ("Colombia", "Caracol"), ("Colombia", "RCN"), ("Entretenimiento Premium", "Telemundo"),
    ("España", "24h"),
}


def nombre_base(linea):
    return " ".join(RE_PARENS.sub("", linea.rsplit(",", 1)[1]).split())


def categoria(grupo, nombre):
    if nombre in A_COLOMBIA:
        return "Colombia"
    if grupo in ("Informativos", "Telemundo Noticias"):
        return "Noticias"
    if grupo in DEPORTES:
        return "Deportes"
    if grupo in OTROS or nombre.startswith("Sony One"):
        return "Otros"
    if grupo in PREMIUM:
        return "Cine y Entretenimiento"
    return grupo


def organizar(lineas):
    cabecera, bloques, actual = [], [], None
    for linea in lineas:
        if linea.startswith("#EXTINF") and "," in linea:
            actual = [linea]
        elif actual is None:
            cabecera.append(linea)
        else:
            actual.append(linea)
            if not linea.startswith("#"):
                bloques.append(actual)
                actual = None

    paises, entradas = [], []
    for bloque in bloques:
        g = RE_GROUP.search(bloque[0])
        grupo = g[1] if g else ""
        nombre = nombre_base(bloque[0])
        destinos = [categoria(grupo, nombre)]
        if (grupo, nombre) in EN_NOTICIAS:
            destinos.append("Noticias")
        for destino in destinos:
            info = RE_GROUP.sub(lambda _: f'group-title="{destino}"', bloque[0])
            entradas.append((destino, nombre, [info] + bloque[1:]))
            if destino not in ORDEN_GRUPOS + AL_FINAL and destino not in paises:
                paises.append(destino)

    grupos = {g: i for i, g in enumerate(ORDEN_GRUPOS + paises + AL_FINAL)}
    aparicion = {}
    for destino, nombre, _ in entradas:
        aparicion.setdefault((destino, nombre), len(aparicion))

    def orden(entrada):
        destino, nombre, _ = entrada
        primeros = PRIMEROS.get(destino, [])
        puesto = primeros.index(nombre) if nombre in primeros else len(primeros)
        return grupos[destino], puesto, aparicion[(destino, nombre)]

    entradas.sort(key=orden)
    return cabecera + [linea for _, _, bloque in entradas for linea in bloque]


def limpiar_sin_uso(en_uso):
    """Borra imagenes que llevan mas de DIAS_SIN_USO fuera de la lista."""
    registro = pathlib.Path("uso.json")
    uso = json.loads(registro.read_text()) if registro.exists() else {}
    hoy = datetime.date.today()
    nuevo, borrados = {}, 0
    for png in sorted(CARPETA.glob("*.png")):
        if png.name in en_uso or png.name not in uso:
            nuevo[png.name] = hoy.isoformat()
        elif (hoy - datetime.date.fromisoformat(uso[png.name])).days > DIAS_SIN_USO:
            png.unlink()
            borrados += 1
        else:
            nuevo[png.name] = uso[png.name]
    registro.write_text(json.dumps(nuevo, indent=0))
    return borrados


def main():
    CARPETA.mkdir(exist_ok=True)

    mios = {
        slug(f.stem[: -len("_LOGOTV")].replace("+", " plus ")): MINE + urllib.parse.quote(f.name)
        for f in pathlib.Path("Television").glob("*_LOGOTV.*")
    }
    if "caracol" in mios:
        mios.setdefault("caracol2", mios["caracol"])

    texto = urllib.request.urlopen(SRC, timeout=60).read().decode("utf-8")
    lineas = [l.strip() for l in texto.splitlines() if l.strip()]
    if not lineas or not lineas[0].startswith("#EXTM3U") or len(lineas) < 100:
        raise SystemExit("La lista original llegó incompleta; no se sobrescribe")

    # repara entradas sin la coma antes del nombre
    lineas = [
        re.sub(r'^(#EXTINF.*")\s*', r"\1,", l) if l.startswith("#EXTINF") and "," not in l else l
        for l in lineas
    ]
    lineas = ordenar_opciones(lineas)
    idx = indice()
    salida = []
    candidatos_por_linea = {}
    cambios = 0
    cuenta, ids, usados, titulos = {}, {}, set(), {}

    for linea in lineas:
        if not (linea.startswith("#EXTINF") and "," in linea):
            salida.append(linea)
            continue

        info, nombre = linea.rsplit(",", 1)
        g = RE_GROUP.search(info)
        grupo = g[1] if g else ""

        m_orig = RE_TVG_LOGO_URL.search(info)
        orig_url = m_orig[1] if m_orig else None

        fox = LAM + "fox-channel-lam.png" if grupo == "FOX" else None
        candidatos = buscar_candidatos(idx, nombre, grupo, mios, fox=fox, m_orig=orig_url)

        fijo = FIJOS.get(slug(RE_OPC.sub("", nombre)))
        fijo = fijo or logo_telemundo(RE_OPC.sub("", nombre))
        if fijo:
            candidatos = [fijo]

        pos = len(salida)
        if candidatos:
            candidatos_por_linea[pos] = tuple(candidatos)
            info = RE_TVG_LOGO.sub("", info) + f' tvg-logo="{candidatos[0]}"'
            cambios += 1

        nombre = RE_OPC.sub("", nombre)
        nombre = RE_BRACKETS.sub("", nombre)
        if grupo in PAISES or grupo == "Colombia":
            nombre = RE_PARENS.sub("", nombre)
        else:
            nombre = RE_NACIONAL.sub("", nombre)
        nombre = " ".join(RE_CALIDAD.sub("", nombre).split())

        # algunas apps ignoran el "+" y juntan DSports + con DSports
        nombre = re.sub(r"(?i)^dsports\s*\+", "DSports Plus", nombre)

        base = (grupo, normalizar_ascii(nombre).replace(" ", ""))
        nombre = titulos.setdefault(base, nombre)
        cuenta[base] = cuenta.get(base, 0) + 1
        parte = (cuenta[base] - 1) // MAXIMO + 1
        if parte > 1:
            nombre = f"{nombre} (más {parte})"

        clave_canal = base + (parte,)
        if clave_canal not in ids:
            original = RE_TVG_ID.search(info)
            nuevo = original[1] if original else ""
            if not nuevo or nuevo.lower() in usados:
                nuevo = f"c{len(ids)}.local"
            usados.add(nuevo.lower())
            ids[clave_canal] = nuevo

        info = RE_TVG_ID_NAME.sub("", info)
        salida.append(f'{info} tvg-id="{ids[clave_canal]}",{nombre}')

    grupos_unicos = list(dict.fromkeys(candidatos_por_linea.values()))
    print("Procesando", len(grupos_unicos), "canales/logos...", flush=True)
    with ThreadPoolExecutor(max_workers=32) as pool:
        hechos = dict(zip(grupos_unicos, pool.map(procesar_candidatos, grupos_unicos)))

    archivos_en_uso = set()
    for pos, cands in candidatos_por_linea.items():
        final_url = hechos.get(cands)
        if final_url:
            if final_url.startswith(MIO):
                archivos_en_uso.add(final_url[len(MIO):])
            info_part, nombre_part = salida[pos].rsplit(",", 1)
            salida[pos] = RE_TVG_LOGO.sub("", info_part) + f' tvg-logo="{final_url}",' + nombre_part

    salida = organizar(salida)
    pathlib.Path("lista.m3u").write_text("\n".join(salida) + "\n", encoding="utf-8")

    borrados = limpiar_sin_uso(archivos_en_uso)

    print(f"{cambios} canales actualizados")
    print(
        f"Resumen: {_STATS['cache']} desde caché | "
        f"{_STATS['nuevos']} nuevos generados | "
        f"{_STATS['fallback']} en fallback original | "
        f"{_STATS['omitidas_fallidas']} reintentos evitados | "
        f"{borrados} imágenes sin uso borradas"
    )


if __name__ == "__main__":
    main()
