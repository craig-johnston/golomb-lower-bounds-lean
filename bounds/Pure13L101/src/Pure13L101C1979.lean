import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20491 : Forces 13 101 8 [3,1,0,0,0,0,0,6,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step20492 : Forces 13 101 8 [3,1,7,0,0,0,0,6,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step20493 : Forces 13 101 8 [3,1,0,7,0,0,0,6,5,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2629231482a9a239482c518828c2),(588,p 0xcb2629229482699e31482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20494 : Forces 13 101 8 [3,1,0,0,7,0,0,6,5,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46988 : Forces 13 101 9 [3,1,0,0,0,7,0,6,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46989 : Forces 13 101 9 [3,1,8,0,0,7,0,6,5,0,0,2] [] Required := by
  refine priced 10003 [(492,p 0x659314918a41528e62668c41862083102),(164,p 0x659314916a41324e61e68841842082102),(82,p 0x659314914a41324e61e58841842082102),(82,p 0x659294914a41324e61e58841842082102),(82,p 0x659294914a41320e61a58841842082102),(1885,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step46990 : Forces 13 101 9 [3,1,0,8,0,7,0,6,5,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46991 : Forces 13 101 9 [3,1,0,0,8,7,0,6,5,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step46992 : Forces 13 101 9 [3,1,0,0,0,7,8,6,5,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step46993 : Forces 13 101 9 [3,1,0,0,0,7,0,6,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96348 : Forces 13 101 10 [3,1,0,0,0,7,0,6,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96349 : Forces 13 101 10 [3,1,9,0,0,7,0,6,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step342264 : Forces 13 101 13 [3,1,0,9,0,7,0,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step342265 : Forces 13 101 13 [3,1,12,9,0,7,0,6,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939878c520528c2944),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step342266 : Forces 13 101 13 [3,1,0,9,12,7,0,6,5,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834618828c2),(527,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step342267 : Forces 13 101 13 [3,1,0,9,0,7,12,6,5,0,8,2] [] Required := by
  refine priced 41 [(2,p 0x64c5246290294726394834618828c2),(3,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step342268 : Forces 13 101 13 [3,1,0,9,0,7,0,6,5,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step246194 : Forces 13 101 12 [3,1,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step342264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342265⟩, True.intro⟩, step342266⟩, True.intro⟩, step342267⟩, True.intro⟩, True.intro⟩, step342268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161220 : Forces 13 101 11 [3,1,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step246194
  decide +kernel

theorem step96350 : Forces 13 101 10 [3,1,0,9,0,7,0,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step161220
  decide +kernel

theorem step96351 : Forces 13 101 10 [3,1,0,0,9,7,0,6,5,0,8,2] [] Required := by
  refine priced 10003 [(287,p 0x19314918a41524e612728f34618830c2),(681,p 0x19314918a41524e612728d2c518828c2),(36,p 0x1729490e73891c318818c2),(71,p 0xb94a4891c318818c2),(36,p 0x91c318818c2)] ?_
  decide +kernel

theorem step96352 : Forces 13 101 10 [3,1,0,0,0,7,9,6,5,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96353 : Forces 13 101 10 [3,1,0,0,0,7,0,6,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46994 : Forces 13 101 9 [3,1,0,0,0,7,0,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step96348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96349⟩, step96350⟩, step96351⟩, True.intro⟩, step96352⟩, True.intro⟩, True.intro⟩, step96353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20495 : Forces 13 101 8 [3,1,0,0,0,7,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step46988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46989⟩, step46990⟩, step46991⟩, True.intro⟩, step46992⟩, True.intro⟩, True.intro⟩, step46993⟩, step46994⟩, True.intro⟩
  decide +kernel

theorem step20496 : Forces 13 101 8 [3,1,0,0,0,0,7,6,5,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step20497 : Forces 13 101 8 [3,1,0,0,0,0,0,6,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step46995 : Forces 13 101 9 [3,1,0,0,0,0,0,6,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step46996 : Forces 13 101 9 [3,1,8,0,0,0,0,6,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161221 : Forces 13 101 11 [3,1,0,8,0,0,0,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step161222 : Forces 13 101 11 [3,1,10,8,0,0,0,6,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step161223 : Forces 13 101 11 [3,1,0,8,10,0,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step342269 : Forces 13 101 13 [3,1,0,8,0,10,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step342270 : Forces 13 101 13 [3,1,12,8,0,10,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939878c520528c2944),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step342271 : Forces 13 101 13 [3,1,0,8,12,10,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step400404 : Forces 13 101 14 [3,1,0,8,0,10,12,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400405 : Forces 13 101 14 [3,1,13,8,0,10,12,6,5,0,7,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step400406 : Forces 13 101 14 [3,1,0,8,13,10,12,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400407 : Forces 13 101 14 [3,1,0,8,0,10,12,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step342272 : Forces 13 101 13 [3,1,0,8,0,10,12,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step400404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400405⟩, True.intro⟩, step400406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342273 : Forces 13 101 13 [3,1,0,8,0,10,0,6,5,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246195 : Forces 13 101 12 [3,1,0,8,0,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step342269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342270⟩, True.intro⟩, step342271⟩, True.intro⟩, step342272⟩, True.intro⟩, True.intro⟩, step342273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161224 : Forces 13 101 11 [3,1,0,8,0,10,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step246195
  decide +kernel

theorem step161225 : Forces 13 101 11 [3,1,0,8,0,0,10,6,5,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314918a40a51c99e31482c518828c2),(2,p 0xd14a50e18c4),(4,p 0x318c)] ?_
  decide +kernel

theorem step161226 : Forces 13 101 11 [3,1,0,8,0,0,0,6,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step96354 : Forces 13 101 10 [3,1,0,8,0,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step161221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161222⟩, True.intro⟩, step161223⟩, step161224⟩, step161225⟩, True.intro⟩, True.intro⟩, step161226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46997 : Forces 13 101 9 [3,1,0,8,0,0,0,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96354
  decide +kernel

theorem step46998 : Forces 13 101 9 [3,1,0,0,8,0,0,6,5,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step161227 : Forces 13 101 11 [3,1,0,0,0,8,0,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161228 : Forces 13 101 11 [3,1,10,0,0,8,0,6,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step342274 : Forces 13 101 13 [3,1,0,10,0,8,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step342275 : Forces 13 101 13 [3,1,12,10,0,8,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939878c520528c2944),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step400408 : Forces 13 101 14 [3,1,0,10,12,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400409 : Forces 13 101 14 [3,1,13,10,12,8,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step430746 : Forces 13 101 15 [3,1,0,10,12,8,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430747 : Forces 13 101 15 [3,1,14,10,12,8,13,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step430748 : Forces 13 101 15 [3,1,0,10,12,8,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step400410 : Forces 13 101 14 [3,1,0,10,12,8,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step430746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400411 : Forces 13 101 14 [3,1,0,10,12,8,0,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step342276 : Forces 13 101 13 [3,1,0,10,12,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step400408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400410⟩, True.intro⟩, True.intro⟩, step400411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400412 : Forces 13 101 14 [3,1,0,10,0,8,12,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400413 : Forces 13 101 14 [3,1,13,10,0,8,12,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step400414 : Forces 13 101 14 [3,1,0,10,13,8,12,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step400415 : Forces 13 101 14 [3,1,0,10,0,8,12,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step342277 : Forces 13 101 13 [3,1,0,10,0,8,12,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step400412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400413⟩, True.intro⟩, step400414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342278 : Forces 13 101 13 [3,1,0,10,0,8,0,6,5,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246196 : Forces 13 101 12 [3,1,0,10,0,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step342274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342275⟩, True.intro⟩, step342276⟩, True.intro⟩, step342277⟩, True.intro⟩, True.intro⟩, step342278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161229 : Forces 13 101 11 [3,1,0,10,0,8,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step246196
  decide +kernel

theorem step342279 : Forces 13 101 13 [3,1,0,0,10,8,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step430749 : Forces 13 101 15 [3,1,12,0,10,8,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step430750 : Forces 13 101 15 [3,1,12,14,10,8,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step443828 : Forces 13 101 16 [3,1,12,0,10,8,14,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443829 : Forces 13 101 16 [3,1,12,15,10,8,14,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step443830 : Forces 13 101 16 [3,1,12,0,10,8,14,6,5,15,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step430751 : Forces 13 101 15 [3,1,12,0,10,8,14,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step443828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430752 : Forces 13 101 15 [3,1,12,0,10,8,0,6,5,14,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41852082102)] ?_
  decide +kernel

theorem step400416 : Forces 13 101 14 [3,1,12,0,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step430749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430750⟩, True.intro⟩, True.intro⟩, step430751⟩, True.intro⟩, True.intro⟩, step430752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342280 : Forces 13 101 13 [3,1,12,0,10,8,0,6,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step400416
  decide +kernel

theorem step400417 : Forces 13 101 14 [3,1,0,12,10,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step400418 : Forces 13 101 14 [3,1,13,12,10,8,0,6,5,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step400419 : Forces 13 101 14 [3,1,0,12,10,8,13,6,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step400420 : Forces 13 101 14 [3,1,0,12,10,8,0,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step342281 : Forces 13 101 13 [3,1,0,12,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step400417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400419⟩, True.intro⟩, True.intro⟩, step400420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342282 : Forces 13 101 13 [3,1,0,0,10,8,12,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342283 : Forces 13 101 13 [3,1,0,0,10,8,0,6,5,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step246197 : Forces 13 101 12 [3,1,0,0,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step342279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342280⟩, step342281⟩, True.intro⟩, True.intro⟩, step342282⟩, True.intro⟩, True.intro⟩, step342283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161230 : Forces 13 101 11 [3,1,0,0,10,8,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step246197
  decide +kernel

theorem step342284 : Forces 13 101 13 [3,1,0,0,0,8,10,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step342285 : Forces 13 101 13 [3,1,12,0,0,8,10,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400421 : Forces 13 101 14 [3,1,0,12,0,8,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400422 : Forces 13 101 14 [3,1,13,12,0,8,10,6,5,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step400423 : Forces 13 101 14 [3,1,0,12,13,8,10,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step400424 : Forces 13 101 14 [3,1,0,12,0,8,10,6,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342286 : Forces 13 101 13 [3,1,0,12,0,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step400421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400422⟩, True.intro⟩, step400423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342287 : Forces 13 101 13 [3,1,0,0,12,8,10,6,5,0,7,2] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step342288 : Forces 13 101 13 [3,1,0,0,0,8,10,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246198 : Forces 13 101 12 [3,1,0,0,0,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step342284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342285⟩, step342286⟩, step342287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161231 : Forces 13 101 11 [3,1,0,0,0,8,10,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step246198
  decide +kernel

theorem step161232 : Forces 13 101 11 [3,1,0,0,0,8,0,6,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96355 : Forces 13 101 10 [3,1,0,0,0,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step161227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161228⟩, step161229⟩, step161230⟩, True.intro⟩, step161231⟩, True.intro⟩, True.intro⟩, step161232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46999 : Forces 13 101 9 [3,1,0,0,0,8,0,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96355
  decide +kernel

theorem step47000 : Forces 13 101 9 [3,1,0,0,0,0,8,6,5,0,7,2] [] Required := by
  refine priced 99 [(1,p 0x326292314818a3954d12c518828c2),(8,p 0x326292314814a39344f2c518828c2),(6,p 0x14a50f2c91c318818c2),(1,p 0x7962108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step47001 : Forces 13 101 9 [3,1,0,0,0,0,0,6,5,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20498 : Forces 13 101 8 [3,1,0,0,0,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step46995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46996⟩, step46997⟩, step46998⟩, step46999⟩, step47000⟩, True.intro⟩, True.intro⟩, step47001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9199 : Forces 13 101 7 [3,1,0,0,0,0,0,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step20491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20492⟩, step20493⟩, step20494⟩, step20495⟩, step20496⟩, True.intro⟩, True.intro⟩, step20497⟩, step20498⟩, True.intro⟩
  decide +kernel

theorem step9200 : Forces 13 101 7 [3,1,0,0,0,0,0,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x19316a18b4954d13cd24418820c2)] ?_
  decide +kernel

theorem step20499 : Forces 13 101 8 [3,1,0,0,0,0,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step20500 : Forces 13 101 8 [3,1,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
