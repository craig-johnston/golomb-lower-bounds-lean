import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39915 : Forces 13 101 9 [1,4,0,6,0,0,0,7,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step39916 : Forces 13 101 9 [1,4,8,6,0,0,0,7,3,0,0,2] [] Required := by
  refine priced 9998 [(256,p 0x659314918a41555320a40c51862883142),(641,p 0x659314918a4134cd18a40a51852882942),(1411,p 0x64a52889a294a)] ?_
  decide +kernel

theorem step39917 : Forces 13 101 9 [1,4,0,6,8,0,0,7,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step83160 : Forces 13 101 10 [1,4,0,6,0,8,0,7,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83161 : Forces 13 101 10 [1,4,9,6,0,8,0,7,3,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step83162 : Forces 13 101 10 [1,4,0,6,9,8,0,7,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83163 : Forces 13 101 10 [1,4,0,6,0,8,9,7,3,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step83164 : Forces 13 101 10 [1,4,0,6,0,8,0,7,3,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step315279 : Forces 13 101 13 [1,4,0,6,0,8,0,7,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315280 : Forces 13 101 13 [1,4,12,6,0,8,0,7,3,0,9,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520a9273131ca40c51862883142),(833,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step315281 : Forces 13 101 13 [1,4,0,6,12,8,0,7,3,0,9,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0xc98a48c520a92730839439c834518828c2),(2,p 0x64c524629054939841ca2c518828c2)] ?_
  decide +kernel

theorem step385508 : Forces 13 101 14 [1,4,0,6,0,8,12,7,3,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385509 : Forces 13 101 14 [1,4,13,6,0,8,12,7,3,0,9,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step385510 : Forces 13 101 14 [1,4,0,6,13,8,12,7,3,0,9,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step385511 : Forces 13 101 14 [1,4,0,6,0,8,12,7,3,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step315282 : Forces 13 101 13 [1,4,0,6,0,8,12,7,3,0,9,2] [] Required := by
  refine splitGap ?_ step385508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385509⟩, True.intro⟩, step385510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315283 : Forces 13 101 13 [1,4,0,6,0,8,0,7,3,12,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step222056 : Forces 13 101 12 [1,4,0,6,0,8,0,7,3,0,9,2] [] Required := by
  refine splitGap ?_ step315279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315280⟩, True.intro⟩, step315281⟩, True.intro⟩, step315282⟩, True.intro⟩, True.intro⟩, step315283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143993 : Forces 13 101 11 [1,4,0,6,0,8,0,7,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222056
  decide +kernel

theorem step83165 : Forces 13 101 10 [1,4,0,6,0,8,0,7,3,0,9,2] [] Required := by
  refine advance 7 9 ?_ step143993
  decide +kernel

theorem step39918 : Forces 13 101 9 [1,4,0,6,0,8,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step83160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83161⟩, True.intro⟩, step83162⟩, True.intro⟩, step83163⟩, True.intro⟩, True.intro⟩, step83164⟩, step83165⟩, True.intro⟩
  decide +kernel

theorem step39919 : Forces 13 101 9 [1,4,0,6,0,0,8,7,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step39920 : Forces 13 101 9 [1,4,0,6,0,0,0,7,3,8,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step39921 : Forces 13 101 9 [1,4,0,6,0,0,0,7,3,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step18001 : Forces 13 101 8 [1,4,0,6,0,0,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step39915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39916⟩, True.intro⟩, step39917⟩, step39918⟩, step39919⟩, True.intro⟩, True.intro⟩, step39920⟩, step39921⟩, True.intro⟩
  decide +kernel

theorem step18002 : Forces 13 101 8 [1,4,0,6,0,0,0,0,3,7,0,2] [] Required := by
  refine priced 10000 [(583,p 0xc98b50c5a4caa99e394834518828c2),(167,p 0xc98b50c5a4caa99e39482c418820c2),(500,p 0xc98b50c5a4aa679e314824418820c2),(500,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step39922 : Forces 13 101 9 [1,4,0,6,0,0,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step39923 : Forces 13 101 9 [1,4,8,6,0,0,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(980,p 0x3262925534cf18a40a51852882942),(196,p 0xc98a4954d13c62902946),(197,p 0x64c5249a67962948),(294,p 0x54a5249a67962948)] ?_
  decide +kernel

theorem step143994 : Forces 13 101 11 [1,4,0,6,8,0,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step143995 : Forces 13 101 11 [1,4,10,6,8,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step222057 : Forces 13 101 12 [1,4,0,6,8,10,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222058 : Forces 13 101 12 [1,4,11,6,8,10,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step315284 : Forces 13 101 13 [1,4,0,6,8,10,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315285 : Forces 13 101 13 [1,4,12,6,8,10,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385512 : Forces 13 101 14 [1,4,0,6,8,10,11,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385513 : Forces 13 101 14 [1,4,13,6,8,10,11,12,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step385514 : Forces 13 101 14 [1,4,0,6,8,10,11,12,3,13,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step315286 : Forces 13 101 13 [1,4,0,6,8,10,11,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315287 : Forces 13 101 13 [1,4,0,6,8,10,11,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step222059 : Forces 13 101 12 [1,4,0,6,8,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315286⟩, True.intro⟩, step315287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222060 : Forces 13 101 12 [1,4,0,6,8,10,0,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step222061 : Forces 13 101 12 [1,4,0,6,8,10,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step143996 : Forces 13 101 11 [1,4,0,6,8,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222059⟩, step222060⟩, True.intro⟩, step222061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222062 : Forces 13 101 12 [1,4,0,6,8,0,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222063 : Forces 13 101 12 [1,4,11,6,8,0,10,0,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c73143988),(1,p 0x1931492a4a0e4c73143988)] ?_
  decide +kernel

theorem step315288 : Forces 13 101 13 [1,4,0,6,8,11,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315289 : Forces 13 101 13 [1,4,12,6,8,11,10,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step315290 : Forces 13 101 13 [1,4,0,6,8,11,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315291 : Forces 13 101 13 [1,4,0,6,8,11,10,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step222064 : Forces 13 101 12 [1,4,0,6,8,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315290⟩, True.intro⟩, step315291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222065 : Forces 13 101 12 [1,4,0,6,8,0,10,11,3,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step222066 : Forces 13 101 12 [1,4,0,6,8,0,10,0,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step143997 : Forces 13 101 11 [1,4,0,6,8,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222063⟩, True.intro⟩, True.intro⟩, step222064⟩, True.intro⟩, step222065⟩, True.intro⟩, step222066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222067 : Forces 13 101 12 [1,4,0,6,8,0,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step222068 : Forces 13 101 12 [1,4,11,6,8,0,0,10,3,0,7,2] [] Required := by
  refine priced 10003 [(769,p 0x32629231482699062873103186),(257,p 0x19314918a4134473143188),(769,p 0x294a22318c)] ?_
  decide +kernel

theorem step315292 : Forces 13 101 13 [1,4,0,6,8,11,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315293 : Forces 13 101 13 [1,4,12,6,8,11,0,10,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step315294 : Forces 13 101 13 [1,4,0,6,8,11,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315295 : Forces 13 101 13 [1,4,0,6,8,11,0,10,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step222069 : Forces 13 101 12 [1,4,0,6,8,11,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315294⟩, True.intro⟩, True.intro⟩, step315295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315296 : Forces 13 101 13 [1,4,0,6,8,0,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315297 : Forces 13 101 13 [1,4,12,6,8,0,11,10,3,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c83143988),(666,p 0x3262924473143188)] ?_
  decide +kernel

theorem step315298 : Forces 13 101 13 [1,4,0,6,8,12,11,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315299 : Forces 13 101 13 [1,4,0,6,8,0,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222070 : Forces 13 101 12 [1,4,0,6,8,0,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315297⟩, True.intro⟩, True.intro⟩, step315298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222071 : Forces 13 101 12 [1,4,0,6,8,0,0,10,3,11,7,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step143998 : Forces 13 101 11 [1,4,0,6,8,0,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222068⟩, True.intro⟩, True.intro⟩, step222069⟩, step222070⟩, True.intro⟩, True.intro⟩, step222071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222072 : Forces 13 101 12 [1,4,0,6,8,0,0,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step222073 : Forces 13 101 12 [1,4,11,6,8,0,0,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step222074 : Forces 13 101 12 [1,4,0,6,8,11,0,0,3,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step222075 : Forces 13 101 12 [1,4,0,6,8,0,11,0,3,10,7,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step222076 : Forces 13 101 12 [1,4,0,6,8,0,0,11,3,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step143999 : Forces 13 101 11 [1,4,0,6,8,0,0,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222073⟩, True.intro⟩, True.intro⟩, step222074⟩, step222075⟩, step222076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83166 : Forces 13 101 10 [1,4,0,6,8,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step143994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143995⟩, True.intro⟩, True.intro⟩, step143996⟩, step143997⟩, step143998⟩, True.intro⟩, step143999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39924 : Forces 13 101 9 [1,4,0,6,8,0,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83166
  decide +kernel

theorem step144000 : Forces 13 101 11 [1,4,0,6,0,8,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222077 : Forces 13 101 12 [1,4,10,6,0,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222078 : Forces 13 101 12 [1,4,10,6,11,8,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step315300 : Forces 13 101 13 [1,4,10,6,0,8,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315301 : Forces 13 101 13 [1,4,10,6,12,8,11,0,3,0,7,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step315302 : Forces 13 101 13 [1,4,10,6,0,8,11,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315303 : Forces 13 101 13 [1,4,10,6,0,8,11,0,3,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step222079 : Forces 13 101 12 [1,4,10,6,0,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315301⟩, True.intro⟩, True.intro⟩, step315302⟩, True.intro⟩, step315303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222080 : Forces 13 101 12 [1,4,10,6,0,8,0,11,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222081 : Forces 13 101 12 [1,4,10,6,0,8,0,0,3,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step144001 : Forces 13 101 11 [1,4,10,6,0,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222078⟩, True.intro⟩, step222079⟩, step222080⟩, True.intro⟩, step222081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222082 : Forces 13 101 12 [1,4,0,6,10,8,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222083 : Forces 13 101 12 [1,4,11,6,10,8,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315304 : Forces 13 101 13 [1,4,0,6,10,8,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315305 : Forces 13 101 13 [1,4,12,6,10,8,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385515 : Forces 13 101 14 [1,4,0,6,10,8,11,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385516 : Forces 13 101 14 [1,4,13,6,10,8,11,12,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step385517 : Forces 13 101 14 [1,4,0,6,10,8,11,12,3,13,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step315306 : Forces 13 101 13 [1,4,0,6,10,8,11,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315307 : Forces 13 101 13 [1,4,0,6,10,8,11,0,3,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step222084 : Forces 13 101 12 [1,4,0,6,10,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315306⟩, True.intro⟩, step315307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315308 : Forces 13 101 13 [1,4,0,6,10,8,0,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315309 : Forces 13 101 13 [1,4,12,6,10,8,0,11,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385518 : Forces 13 101 14 [1,4,0,6,10,8,12,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385519 : Forces 13 101 14 [1,4,13,6,10,8,12,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step385520 : Forces 13 101 14 [1,4,0,6,10,8,12,11,3,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step315310 : Forces 13 101 13 [1,4,0,6,10,8,12,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step385518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315311 : Forces 13 101 13 [1,4,0,6,10,8,0,11,3,12,7,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step222085 : Forces 13 101 12 [1,4,0,6,10,8,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315310⟩, True.intro⟩, True.intro⟩, step315311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222086 : Forces 13 101 12 [1,4,0,6,10,8,0,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step144002 : Forces 13 101 11 [1,4,0,6,10,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222084⟩, step222085⟩, True.intro⟩, step222086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222087 : Forces 13 101 12 [1,4,0,6,0,8,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315312 : Forces 13 101 13 [1,4,11,6,0,8,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315313 : Forces 13 101 13 [1,4,11,6,12,8,10,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315314 : Forces 13 101 13 [1,4,11,6,0,8,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315315 : Forces 13 101 13 [1,4,11,6,0,8,10,0,3,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step222088 : Forces 13 101 12 [1,4,11,6,0,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315313⟩, True.intro⟩, True.intro⟩, step315314⟩, True.intro⟩, step315315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315316 : Forces 13 101 13 [1,4,0,6,11,8,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315317 : Forces 13 101 13 [1,4,12,6,11,8,10,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315318 : Forces 13 101 13 [1,4,0,6,11,8,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315319 : Forces 13 101 13 [1,4,0,6,11,8,10,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step222089 : Forces 13 101 12 [1,4,0,6,11,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315318⟩, True.intro⟩, step315319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315320 : Forces 13 101 13 [1,4,0,6,0,8,10,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315321 : Forces 13 101 13 [1,4,12,6,0,8,10,11,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315322 : Forces 13 101 13 [1,4,0,6,12,8,10,11,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315323 : Forces 13 101 13 [1,4,0,6,0,8,10,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222090 : Forces 13 101 12 [1,4,0,6,0,8,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315321⟩, True.intro⟩, step315322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222091 : Forces 13 101 12 [1,4,0,6,0,8,10,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144003 : Forces 13 101 11 [1,4,0,6,0,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222088⟩, True.intro⟩, step222089⟩, True.intro⟩, True.intro⟩, step222090⟩, True.intro⟩, step222091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222092 : Forces 13 101 12 [1,4,0,6,0,8,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315324 : Forces 13 101 13 [1,4,11,6,0,8,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315325 : Forces 13 101 13 [1,4,11,6,12,8,0,10,3,0,7,2] [] Required := by
  refine priced 10001 [(417,p 0xc98a48c520a92730939439c8),(833,p 0x32629229482649cc)] ?_
  decide +kernel

theorem step315326 : Forces 13 101 13 [1,4,11,6,0,8,12,10,3,0,7,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step315327 : Forces 13 101 13 [1,4,11,6,0,8,0,10,3,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step222093 : Forces 13 101 12 [1,4,11,6,0,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315325⟩, True.intro⟩, step315326⟩, True.intro⟩, True.intro⟩, step315327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315328 : Forces 13 101 13 [1,4,0,6,11,8,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315329 : Forces 13 101 13 [1,4,12,6,11,8,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315330 : Forces 13 101 13 [1,4,0,6,11,8,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315331 : Forces 13 101 13 [1,4,0,6,11,8,0,10,3,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step222094 : Forces 13 101 12 [1,4,0,6,11,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315330⟩, True.intro⟩, True.intro⟩, step315331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315332 : Forces 13 101 13 [1,4,0,6,0,8,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422859 : Forces 13 101 15 [1,4,12,6,0,8,11,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422860 : Forces 13 101 15 [1,4,12,6,14,8,11,10,3,0,7,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step422861 : Forces 13 101 15 [1,4,12,6,0,8,11,10,3,14,7,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step385521 : Forces 13 101 14 [1,4,12,6,0,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step422859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315333 : Forces 13 101 13 [1,4,12,6,0,8,11,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385521
  decide +kernel

theorem step422862 : Forces 13 101 15 [1,4,0,6,12,8,11,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422863 : Forces 13 101 15 [1,4,14,6,12,8,11,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step422864 : Forces 13 101 15 [1,4,0,6,12,8,11,10,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step385522 : Forces 13 101 14 [1,4,0,6,12,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step422862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315334 : Forces 13 101 13 [1,4,0,6,12,8,11,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385522
  decide +kernel

theorem step315335 : Forces 13 101 13 [1,4,0,6,0,8,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222095 : Forces 13 101 12 [1,4,0,6,0,8,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315333⟩, True.intro⟩, step315334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222096 : Forces 13 101 12 [1,4,0,6,0,8,0,10,3,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144004 : Forces 13 101 11 [1,4,0,6,0,8,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222093⟩, True.intro⟩, step222094⟩, True.intro⟩, step222095⟩, True.intro⟩, True.intro⟩, step222096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222097 : Forces 13 101 12 [1,4,0,6,0,8,0,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222098 : Forces 13 101 12 [1,4,11,6,0,8,0,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step222099 : Forces 13 101 12 [1,4,0,6,11,8,0,0,3,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step222100 : Forces 13 101 12 [1,4,0,6,0,8,11,0,3,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step222101 : Forces 13 101 12 [1,4,0,6,0,8,0,11,3,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144005 : Forces 13 101 11 [1,4,0,6,0,8,0,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222098⟩, True.intro⟩, step222099⟩, True.intro⟩, step222100⟩, step222101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83167 : Forces 13 101 10 [1,4,0,6,0,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144001⟩, True.intro⟩, step144002⟩, True.intro⟩, step144003⟩, step144004⟩, True.intro⟩, step144005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39925 : Forces 13 101 9 [1,4,0,6,0,8,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83167
  decide +kernel

theorem step144006 : Forces 13 101 11 [1,4,0,6,0,0,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step144007 : Forces 13 101 11 [1,4,10,6,0,0,8,0,3,0,7,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4cf18a40a51852882942),(345,p 0x325a924c941c79a2948),(345,p 0x2e52924c941c7962948)] ?_
  decide +kernel

theorem step222102 : Forces 13 101 12 [1,4,0,6,10,0,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222103 : Forces 13 101 12 [1,4,11,6,10,0,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315336 : Forces 13 101 13 [1,4,0,6,10,11,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315337 : Forces 13 101 13 [1,4,12,6,10,11,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step385523 : Forces 13 101 14 [1,4,0,6,10,11,8,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385524 : Forces 13 101 14 [1,4,13,6,10,11,8,12,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385525 : Forces 13 101 14 [1,4,0,6,10,11,8,12,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315338 : Forces 13 101 13 [1,4,0,6,10,11,8,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315339 : Forces 13 101 13 [1,4,0,6,10,11,8,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step222104 : Forces 13 101 12 [1,4,0,6,10,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315338⟩, True.intro⟩, step315339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315340 : Forces 13 101 13 [1,4,0,6,10,0,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315341 : Forces 13 101 13 [1,4,12,6,10,0,8,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step315342 : Forces 13 101 13 [1,4,0,6,10,12,8,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step315343 : Forces 13 101 13 [1,4,0,6,10,0,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222105 : Forces 13 101 12 [1,4,0,6,10,0,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315341⟩, True.intro⟩, True.intro⟩, step315342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315344 : Forces 13 101 13 [1,4,0,6,10,0,8,0,3,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315345 : Forces 13 101 13 [1,4,12,6,10,0,8,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step315346 : Forces 13 101 13 [1,4,0,6,10,12,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step315347 : Forces 13 101 13 [1,4,0,6,10,0,8,12,3,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222106 : Forces 13 101 12 [1,4,0,6,10,0,8,0,3,11,7,2] [] Required := by
  refine splitGap ?_ step315344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315345⟩, True.intro⟩, True.intro⟩, step315346⟩, True.intro⟩, step315347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144008 : Forces 13 101 11 [1,4,0,6,10,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222103⟩, True.intro⟩, True.intro⟩, step222104⟩, True.intro⟩, step222105⟩, True.intro⟩, step222106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222107 : Forces 13 101 12 [1,4,0,6,0,10,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315348 : Forces 13 101 13 [1,4,11,6,0,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315349 : Forces 13 101 13 [1,4,11,6,12,10,8,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315350 : Forces 13 101 13 [1,4,11,6,0,10,8,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315351 : Forces 13 101 13 [1,4,11,6,0,10,8,0,3,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step222108 : Forces 13 101 12 [1,4,11,6,0,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315349⟩, True.intro⟩, True.intro⟩, step315350⟩, True.intro⟩, step315351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315352 : Forces 13 101 13 [1,4,0,6,11,10,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315353 : Forces 13 101 13 [1,4,12,6,11,10,8,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step385526 : Forces 13 101 14 [1,4,0,6,11,10,8,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385527 : Forces 13 101 14 [1,4,13,6,11,10,8,12,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385528 : Forces 13 101 14 [1,4,0,6,11,10,8,12,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315354 : Forces 13 101 13 [1,4,0,6,11,10,8,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315355 : Forces 13 101 13 [1,4,0,6,11,10,8,0,3,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step222109 : Forces 13 101 12 [1,4,0,6,11,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315354⟩, True.intro⟩, step315355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315356 : Forces 13 101 13 [1,4,0,6,0,10,8,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315357 : Forces 13 101 13 [1,4,12,6,0,10,8,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step315358 : Forces 13 101 13 [1,4,0,6,12,10,8,11,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step315359 : Forces 13 101 13 [1,4,0,6,0,10,8,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222110 : Forces 13 101 12 [1,4,0,6,0,10,8,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315357⟩, True.intro⟩, step315358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222111 : Forces 13 101 12 [1,4,0,6,0,10,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step144009 : Forces 13 101 11 [1,4,0,6,0,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222108⟩, True.intro⟩, step222109⟩, True.intro⟩, True.intro⟩, step222110⟩, True.intro⟩, step222111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222112 : Forces 13 101 12 [1,4,0,6,0,0,8,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222113 : Forces 13 101 12 [1,4,11,6,0,0,8,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step315360 : Forces 13 101 13 [1,4,0,6,11,0,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315361 : Forces 13 101 13 [1,4,12,6,11,0,8,10,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step422865 : Forces 13 101 15 [1,4,0,6,11,12,8,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422866 : Forces 13 101 15 [1,4,14,6,11,12,8,10,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step422867 : Forces 13 101 15 [1,4,0,6,11,12,8,10,3,14,7,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step385529 : Forces 13 101 14 [1,4,0,6,11,12,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step422865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315362 : Forces 13 101 13 [1,4,0,6,11,12,8,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385529
  decide +kernel

theorem step315363 : Forces 13 101 13 [1,4,0,6,11,0,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222114 : Forces 13 101 12 [1,4,0,6,11,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315361⟩, True.intro⟩, True.intro⟩, step315362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315364 : Forces 13 101 13 [1,4,0,6,0,11,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315365 : Forces 13 101 13 [1,4,12,6,0,11,8,10,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step315366 : Forces 13 101 13 [1,4,0,6,12,11,8,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step315367 : Forces 13 101 13 [1,4,0,6,0,11,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222115 : Forces 13 101 12 [1,4,0,6,0,11,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315365⟩, True.intro⟩, step315366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222116 : Forces 13 101 12 [1,4,0,6,0,0,8,10,3,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step144010 : Forces 13 101 11 [1,4,0,6,0,0,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222113⟩, True.intro⟩, step222114⟩, step222115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144011 : Forces 13 101 11 [1,4,0,6,0,0,8,0,3,10,7,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step83168 : Forces 13 101 10 [1,4,0,6,0,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144007⟩, True.intro⟩, step144008⟩, step144009⟩, True.intro⟩, step144010⟩, True.intro⟩, step144011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39926 : Forces 13 101 9 [1,4,0,6,0,0,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83168
  decide +kernel

theorem step144012 : Forces 13 101 11 [1,4,0,6,0,0,0,8,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step144013 : Forces 13 101 11 [1,4,10,6,0,0,0,8,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x89a294a)] ?_
  decide +kernel

theorem step315368 : Forces 13 101 13 [1,4,0,6,10,0,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step315369 : Forces 13 101 13 [1,4,12,6,10,0,0,8,3,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step385530 : Forces 13 101 14 [1,4,0,6,10,12,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385531 : Forces 13 101 14 [1,4,13,6,10,12,0,8,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step422868 : Forces 13 101 15 [1,4,0,6,10,12,13,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422869 : Forces 13 101 15 [1,4,14,6,10,12,13,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step422870 : Forces 13 101 15 [1,4,0,6,10,12,13,8,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step385532 : Forces 13 101 14 [1,4,0,6,10,12,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385533 : Forces 13 101 14 [1,4,0,6,10,12,0,8,3,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step315370 : Forces 13 101 13 [1,4,0,6,10,12,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385532⟩, True.intro⟩, True.intro⟩, step385533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385534 : Forces 13 101 14 [1,4,0,6,10,0,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385535 : Forces 13 101 14 [1,4,13,6,10,0,12,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385536 : Forces 13 101 14 [1,4,0,6,10,13,12,8,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385537 : Forces 13 101 14 [1,4,0,6,10,0,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315371 : Forces 13 101 13 [1,4,0,6,10,0,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385535⟩, True.intro⟩, True.intro⟩, step385536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315372 : Forces 13 101 13 [1,4,0,6,10,0,0,8,3,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c831431882c518828c2)] ?_
  decide +kernel

theorem step222117 : Forces 13 101 12 [1,4,0,6,10,0,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315369⟩, True.intro⟩, True.intro⟩, step315370⟩, step315371⟩, True.intro⟩, True.intro⟩, step315372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144014 : Forces 13 101 11 [1,4,0,6,10,0,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222117
  decide +kernel

theorem step315373 : Forces 13 101 13 [1,4,0,6,0,10,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385538 : Forces 13 101 14 [1,4,12,6,0,10,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385539 : Forces 13 101 14 [1,4,12,6,13,10,0,8,3,0,7,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step385540 : Forces 13 101 14 [1,4,12,6,0,10,13,8,3,0,7,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step385541 : Forces 13 101 14 [1,4,12,6,0,10,0,8,3,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step315374 : Forces 13 101 13 [1,4,12,6,0,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385539⟩, True.intro⟩, step385540⟩, True.intro⟩, True.intro⟩, step385541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385542 : Forces 13 101 14 [1,4,0,6,12,10,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385543 : Forces 13 101 14 [1,4,13,6,12,10,0,8,3,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step422871 : Forces 13 101 15 [1,4,0,6,12,10,13,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422872 : Forces 13 101 15 [1,4,14,6,12,10,13,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step422873 : Forces 13 101 15 [1,4,0,6,12,10,13,8,3,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step385544 : Forces 13 101 14 [1,4,0,6,12,10,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385545 : Forces 13 101 14 [1,4,0,6,12,10,0,8,3,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step315375 : Forces 13 101 13 [1,4,0,6,12,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385544⟩, True.intro⟩, True.intro⟩, step385545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385546 : Forces 13 101 14 [1,4,0,6,0,10,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385547 : Forces 13 101 14 [1,4,13,6,0,10,12,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385548 : Forces 13 101 14 [1,4,0,6,13,10,12,8,3,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385549 : Forces 13 101 14 [1,4,0,6,0,10,12,8,3,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step315376 : Forces 13 101 13 [1,4,0,6,0,10,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385547⟩, True.intro⟩, step385548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315377 : Forces 13 101 13 [1,4,0,6,0,10,0,8,3,12,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step222118 : Forces 13 101 12 [1,4,0,6,0,10,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315374⟩, True.intro⟩, step315375⟩, True.intro⟩, step315376⟩, True.intro⟩, True.intro⟩, step315377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144015 : Forces 13 101 11 [1,4,0,6,0,10,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222118
  decide +kernel

theorem step315378 : Forces 13 101 13 [1,4,0,6,0,0,10,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step315379 : Forces 13 101 13 [1,4,12,6,0,0,10,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step315380 : Forces 13 101 13 [1,4,0,6,12,0,10,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step385550 : Forces 13 101 14 [1,4,0,6,0,12,10,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385551 : Forces 13 101 14 [1,4,13,6,0,12,10,8,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step422874 : Forces 13 101 15 [1,4,0,6,13,12,10,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422875 : Forces 13 101 15 [1,4,14,6,13,12,10,8,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step422876 : Forces 13 101 15 [1,4,0,6,13,12,10,8,3,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step385552 : Forces 13 101 14 [1,4,0,6,13,12,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385553 : Forces 13 101 14 [1,4,0,6,0,12,10,8,3,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step315381 : Forces 13 101 13 [1,4,0,6,0,12,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385551⟩, True.intro⟩, step385552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315382 : Forces 13 101 13 [1,4,0,6,0,0,10,8,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222119 : Forces 13 101 12 [1,4,0,6,0,0,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315379⟩, True.intro⟩, step315380⟩, step315381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144016 : Forces 13 101 11 [1,4,0,6,0,0,10,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222119
  decide +kernel

theorem step144017 : Forces 13 101 11 [1,4,0,6,0,0,0,8,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step83169 : Forces 13 101 10 [1,4,0,6,0,0,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step144012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144013⟩, True.intro⟩, step144014⟩, step144015⟩, step144016⟩, True.intro⟩, True.intro⟩, step144017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39927 : Forces 13 101 9 [1,4,0,6,0,0,0,8,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83169
  decide +kernel

theorem step39928 : Forces 13 101 9 [1,4,0,6,0,0,0,0,3,8,7,2] [] Required := by
  refine priced 20 [(1,p 0xcaa99e39482c418820c2),(1,p 0xca679e31482c418820c2),(1,p 0xa9e79a314824418820c2),(3,p 0x79a294a)] ?_
  decide +kernel

theorem step18003 : Forces 13 101 8 [1,4,0,6,0,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step39922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39923⟩, True.intro⟩, step39924⟩, step39925⟩, step39926⟩, step39927⟩, True.intro⟩, step39928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18004 : Forces 13 101 8 [1,4,0,0,6,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
