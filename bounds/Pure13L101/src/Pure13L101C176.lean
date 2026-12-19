import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24489 : Forces 13 101 9 [1,2,0,6,0,0,0,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step24490 : Forces 13 101 9 [1,2,8,6,0,0,0,0,7,0,5,4] [] Required := by
  refine priced 9999 [(251,p 0x3262926554d118a40c51862882942),(171,p 0x3262926534d118a40c51862882942),(251,p 0x32629255344f14a40a51852882942),(164,p 0x193149269a278a520528c2944),(178,p 0x64a5249a689e2948),(105,p 0x64a5249a289a2948),(171,p 0x192949268a2314a),(181,p 0x1929492689e314a),(101,p 0x314a2689e314a),(4,p 0x314a2289e314a),(177,p 0x2d4a2289e314a),(321,p 0x79a294a)] ?_
  decide +kernel

theorem step106191 : Forces 13 101 11 [1,2,0,6,8,0,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106192 : Forces 13 101 11 [1,2,10,6,8,0,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step171504 : Forces 13 101 12 [1,2,0,6,8,10,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171505 : Forces 13 101 12 [1,2,11,6,8,10,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259273 : Forces 13 101 13 [1,2,0,6,8,10,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259274 : Forces 13 101 13 [1,2,12,6,8,10,11,0,7,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step351704 : Forces 13 101 14 [1,2,0,6,8,10,11,12,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351705 : Forces 13 101 14 [1,2,13,6,8,10,11,12,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step351706 : Forces 13 101 14 [1,2,0,6,8,10,11,12,7,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step259275 : Forces 13 101 13 [1,2,0,6,8,10,11,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step351704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259276 : Forces 13 101 13 [1,2,0,6,8,10,11,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171506 : Forces 13 101 12 [1,2,0,6,8,10,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259275⟩, True.intro⟩, step259276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171507 : Forces 13 101 12 [1,2,0,6,8,10,0,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171508 : Forces 13 101 12 [1,2,0,6,8,10,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106193 : Forces 13 101 11 [1,2,0,6,8,10,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171506⟩, step171507⟩, True.intro⟩, step171508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171509 : Forces 13 101 12 [1,2,0,6,8,0,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171510 : Forces 13 101 12 [1,2,11,6,8,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step259277 : Forces 13 101 13 [1,2,0,6,8,11,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259278 : Forces 13 101 13 [1,2,12,6,8,11,10,0,7,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step259279 : Forces 13 101 13 [1,2,0,6,8,11,10,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step259280 : Forces 13 101 13 [1,2,0,6,8,11,10,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171511 : Forces 13 101 12 [1,2,0,6,8,11,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259279⟩, True.intro⟩, step259280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259281 : Forces 13 101 13 [1,2,0,6,8,0,10,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259282 : Forces 13 101 13 [1,2,12,6,8,0,10,11,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step351707 : Forces 13 101 14 [1,2,0,6,8,12,10,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351708 : Forces 13 101 14 [1,2,13,6,8,12,10,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step351709 : Forces 13 101 14 [1,2,0,6,8,12,10,11,7,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step259283 : Forces 13 101 13 [1,2,0,6,8,12,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step351707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259284 : Forces 13 101 13 [1,2,0,6,8,0,10,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171512 : Forces 13 101 12 [1,2,0,6,8,0,10,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259282⟩, True.intro⟩, True.intro⟩, step259283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259285 : Forces 13 101 13 [1,2,0,6,8,0,10,0,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259286 : Forces 13 101 13 [1,2,12,6,8,0,10,0,7,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259287 : Forces 13 101 13 [1,2,0,6,8,12,10,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step351710 : Forces 13 101 14 [1,2,0,6,8,0,10,12,7,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step351711 : Forces 13 101 14 [1,2,13,6,8,0,10,12,7,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351712 : Forces 13 101 14 [1,2,0,6,8,13,10,12,7,11,5,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step259288 : Forces 13 101 13 [1,2,0,6,8,0,10,12,7,11,5,4] [] Required := by
  refine splitGap ?_ step351710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351711⟩, True.intro⟩, True.intro⟩, step351712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171513 : Forces 13 101 12 [1,2,0,6,8,0,10,0,7,11,5,4] [] Required := by
  refine splitGap ?_ step259285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259286⟩, True.intro⟩, True.intro⟩, step259287⟩, True.intro⟩, step259288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106194 : Forces 13 101 11 [1,2,0,6,8,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171510⟩, True.intro⟩, True.intro⟩, step171511⟩, True.intro⟩, step171512⟩, True.intro⟩, step171513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171514 : Forces 13 101 12 [1,2,0,6,8,0,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171515 : Forces 13 101 12 [1,2,11,6,8,0,0,10,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step259289 : Forces 13 101 13 [1,2,0,6,8,11,0,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259290 : Forces 13 101 13 [1,2,12,6,8,11,0,10,7,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step351713 : Forces 13 101 14 [1,2,0,6,8,11,12,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351714 : Forces 13 101 14 [1,2,13,6,8,11,12,10,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step351715 : Forces 13 101 14 [1,2,0,6,8,11,12,10,7,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step259291 : Forces 13 101 13 [1,2,0,6,8,11,12,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step351713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259292 : Forces 13 101 13 [1,2,0,6,8,11,0,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171516 : Forces 13 101 12 [1,2,0,6,8,11,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259291⟩, True.intro⟩, True.intro⟩, step259292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259293 : Forces 13 101 13 [1,2,0,6,8,0,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259294 : Forces 13 101 13 [1,2,12,6,8,0,11,10,7,0,5,4] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step351716 : Forces 13 101 14 [1,2,0,6,8,12,11,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351717 : Forces 13 101 14 [1,2,13,6,8,12,11,10,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step351718 : Forces 13 101 14 [1,2,0,6,8,12,11,10,7,13,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step259295 : Forces 13 101 13 [1,2,0,6,8,12,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step351716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259296 : Forces 13 101 13 [1,2,0,6,8,0,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171517 : Forces 13 101 12 [1,2,0,6,8,0,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259294⟩, True.intro⟩, True.intro⟩, step259295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171518 : Forces 13 101 12 [1,2,0,6,8,0,0,10,7,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step106195 : Forces 13 101 11 [1,2,0,6,8,0,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171515⟩, True.intro⟩, True.intro⟩, step171516⟩, step171517⟩, True.intro⟩, True.intro⟩, step171518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171519 : Forces 13 101 12 [1,2,0,6,8,0,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step171520 : Forces 13 101 12 [1,2,11,6,8,0,0,0,7,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171521 : Forces 13 101 12 [1,2,0,6,8,11,0,0,7,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step259297 : Forces 13 101 13 [1,2,0,6,8,0,11,0,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step259298 : Forces 13 101 13 [1,2,12,6,8,0,11,0,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259299 : Forces 13 101 13 [1,2,0,6,8,12,11,0,7,10,5,4] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step259300 : Forces 13 101 13 [1,2,0,6,8,0,11,12,7,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step171522 : Forces 13 101 12 [1,2,0,6,8,0,11,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step259297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259298⟩, True.intro⟩, True.intro⟩, step259299⟩, True.intro⟩, step259300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171523 : Forces 13 101 12 [1,2,0,6,8,0,0,11,7,10,5,4] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step106196 : Forces 13 101 11 [1,2,0,6,8,0,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171520⟩, True.intro⟩, True.intro⟩, step171521⟩, step171522⟩, step171523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54949 : Forces 13 101 10 [1,2,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106192⟩, True.intro⟩, True.intro⟩, step106193⟩, step106194⟩, step106195⟩, True.intro⟩, step106196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24491 : Forces 13 101 9 [1,2,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54949
  decide +kernel

theorem step106197 : Forces 13 101 11 [1,2,0,6,0,8,0,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106198 : Forces 13 101 11 [1,2,10,6,0,8,0,0,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step171524 : Forces 13 101 12 [1,2,0,6,10,8,0,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171525 : Forces 13 101 12 [1,2,11,6,10,8,0,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step259301 : Forces 13 101 13 [1,2,0,6,10,8,11,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259302 : Forces 13 101 13 [1,2,12,6,10,8,11,0,7,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step259303 : Forces 13 101 13 [1,2,0,6,10,8,11,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259304 : Forces 13 101 13 [1,2,0,6,10,8,11,0,7,12,5,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step171526 : Forces 13 101 12 [1,2,0,6,10,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259303⟩, True.intro⟩, step259304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171527 : Forces 13 101 12 [1,2,0,6,10,8,0,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171528 : Forces 13 101 12 [1,2,0,6,10,8,0,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106199 : Forces 13 101 11 [1,2,0,6,10,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171526⟩, step171527⟩, True.intro⟩, step171528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171529 : Forces 13 101 12 [1,2,0,6,0,8,10,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171530 : Forces 13 101 12 [1,2,11,6,0,8,10,0,7,0,5,4] [] Required := by
  refine priced 10002 [(1053,p 0xc98a495250712830f18a40a51852882942),(526,p 0x192d49264a0e21061a2948)] ?_
  decide +kernel

theorem step259305 : Forces 13 101 13 [1,2,0,6,11,8,10,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259306 : Forces 13 101 13 [1,2,12,6,11,8,10,0,7,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259307 : Forces 13 101 13 [1,2,0,6,11,8,10,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step259308 : Forces 13 101 13 [1,2,0,6,11,8,10,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171531 : Forces 13 101 12 [1,2,0,6,11,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259307⟩, True.intro⟩, step259308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171532 : Forces 13 101 12 [1,2,0,6,0,8,10,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171533 : Forces 13 101 12 [1,2,0,6,0,8,10,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106200 : Forces 13 101 11 [1,2,0,6,0,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171530⟩, True.intro⟩, step171531⟩, True.intro⟩, True.intro⟩, step171532⟩, True.intro⟩, step171533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171534 : Forces 13 101 12 [1,2,0,6,0,8,0,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171535 : Forces 13 101 12 [1,2,11,6,0,8,0,10,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step171536 : Forces 13 101 12 [1,2,0,6,11,8,0,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259309 : Forces 13 101 13 [1,2,0,6,0,8,11,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259310 : Forces 13 101 13 [1,2,12,6,0,8,11,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step351719 : Forces 13 101 14 [1,2,0,6,12,8,11,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351720 : Forces 13 101 14 [1,2,13,6,12,8,11,10,7,0,5,4] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step351721 : Forces 13 101 14 [1,2,0,6,12,8,11,10,7,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step259311 : Forces 13 101 13 [1,2,0,6,12,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step351719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259312 : Forces 13 101 13 [1,2,0,6,0,8,11,10,7,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171537 : Forces 13 101 12 [1,2,0,6,0,8,11,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259310⟩, True.intro⟩, step259311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171538 : Forces 13 101 12 [1,2,0,6,0,8,0,10,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106201 : Forces 13 101 11 [1,2,0,6,0,8,0,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171535⟩, True.intro⟩, step171536⟩, True.intro⟩, step171537⟩, True.intro⟩, True.intro⟩, step171538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171539 : Forces 13 101 12 [1,2,0,6,0,8,0,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171540 : Forces 13 101 12 [1,2,11,6,0,8,0,0,7,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171541 : Forces 13 101 12 [1,2,0,6,11,8,0,0,7,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step171542 : Forces 13 101 12 [1,2,0,6,0,8,11,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step171543 : Forces 13 101 12 [1,2,0,6,0,8,0,11,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106202 : Forces 13 101 11 [1,2,0,6,0,8,0,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171540⟩, True.intro⟩, step171541⟩, True.intro⟩, step171542⟩, step171543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54950 : Forces 13 101 10 [1,2,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106198⟩, True.intro⟩, step106199⟩, True.intro⟩, step106200⟩, step106201⟩, True.intro⟩, step106202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24492 : Forces 13 101 9 [1,2,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54950
  decide +kernel

theorem step106203 : Forces 13 101 11 [1,2,0,6,0,0,8,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106204 : Forces 13 101 11 [1,2,10,6,0,0,8,0,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step171544 : Forces 13 101 12 [1,2,0,6,10,0,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171545 : Forces 13 101 12 [1,2,11,6,10,0,8,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step259313 : Forces 13 101 13 [1,2,0,6,10,11,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259314 : Forces 13 101 13 [1,2,12,6,10,11,8,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step259315 : Forces 13 101 13 [1,2,0,6,10,11,8,12,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259316 : Forces 13 101 13 [1,2,0,6,10,11,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171546 : Forces 13 101 12 [1,2,0,6,10,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259315⟩, True.intro⟩, step259316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259317 : Forces 13 101 13 [1,2,0,6,10,0,8,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259318 : Forces 13 101 13 [1,2,12,6,10,0,8,11,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step351722 : Forces 13 101 14 [1,2,0,6,10,12,8,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351723 : Forces 13 101 14 [1,2,13,6,10,12,8,11,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step351724 : Forces 13 101 14 [1,2,0,6,10,12,8,11,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259319 : Forces 13 101 13 [1,2,0,6,10,12,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step351722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259320 : Forces 13 101 13 [1,2,0,6,10,0,8,11,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171547 : Forces 13 101 12 [1,2,0,6,10,0,8,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step259317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259318⟩, True.intro⟩, True.intro⟩, step259319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171548 : Forces 13 101 12 [1,2,0,6,10,0,8,0,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106205 : Forces 13 101 11 [1,2,0,6,10,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171545⟩, True.intro⟩, True.intro⟩, step171546⟩, True.intro⟩, step171547⟩, True.intro⟩, step171548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171549 : Forces 13 101 12 [1,2,0,6,0,10,8,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171550 : Forces 13 101 12 [1,2,11,6,0,10,8,0,7,0,5,4] [] Required := by
  refine priced 10002 [(1053,p 0xc98a495250712830f18a40a51852882942),(526,p 0x192d49264a0e21061a2948)] ?_
  decide +kernel

theorem step259321 : Forces 13 101 13 [1,2,0,6,11,10,8,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259322 : Forces 13 101 13 [1,2,12,6,11,10,8,0,7,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259323 : Forces 13 101 13 [1,2,0,6,11,10,8,12,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259324 : Forces 13 101 13 [1,2,0,6,11,10,8,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171551 : Forces 13 101 12 [1,2,0,6,11,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step259321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259323⟩, True.intro⟩, step259324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171552 : Forces 13 101 12 [1,2,0,6,0,10,8,11,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171553 : Forces 13 101 12 [1,2,0,6,0,10,8,0,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106206 : Forces 13 101 11 [1,2,0,6,0,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step171549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171550⟩, True.intro⟩, step171551⟩, True.intro⟩, True.intro⟩, step171552⟩, True.intro⟩, step171553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171554 : Forces 13 101 12 [1,2,0,6,0,0,8,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171555 : Forces 13 101 12 [1,2,11,6,0,0,8,10,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step171556 : Forces 13 101 12 [1,2,0,6,11,0,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step259325 : Forces 13 101 13 [1,2,0,6,0,11,8,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259326 : Forces 13 101 13 [1,2,12,6,0,11,8,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259327 : Forces 13 101 13 [1,2,0,6,12,11,8,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259328 : Forces 13 101 13 [1,2,0,6,0,11,8,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step171557 : Forces 13 101 12 [1,2,0,6,0,11,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step259325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259326⟩, True.intro⟩, step259327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171558 : Forces 13 101 12 [1,2,0,6,0,0,8,10,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106207 : Forces 13 101 11 [1,2,0,6,0,0,8,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step171554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171555⟩, True.intro⟩, step171556⟩, step171557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171559 : Forces 13 101 12 [1,2,0,6,0,0,8,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step171560 : Forces 13 101 12 [1,2,11,6,0,0,8,0,7,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171561 : Forces 13 101 12 [1,2,0,6,11,0,8,0,7,10,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171562 : Forces 13 101 12 [1,2,0,6,0,11,8,0,7,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step171563 : Forces 13 101 12 [1,2,0,6,0,0,8,11,7,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step106208 : Forces 13 101 11 [1,2,0,6,0,0,8,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step171559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171560⟩, True.intro⟩, step171561⟩, step171562⟩, True.intro⟩, step171563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54951 : Forces 13 101 10 [1,2,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106204⟩, True.intro⟩, step106205⟩, step106206⟩, True.intro⟩, step106207⟩, True.intro⟩, step106208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24493 : Forces 13 101 9 [1,2,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54951
  decide +kernel

theorem step106209 : Forces 13 101 11 [1,2,0,6,0,0,0,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106210 : Forces 13 101 11 [1,2,10,6,0,0,0,8,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step171564 : Forces 13 101 12 [1,2,0,6,10,0,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171565 : Forces 13 101 12 [1,2,11,6,10,0,0,8,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step259329 : Forces 13 101 13 [1,2,0,6,10,11,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259330 : Forces 13 101 13 [1,2,12,6,10,11,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259331 : Forces 13 101 13 [1,2,0,6,10,11,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259332 : Forces 13 101 13 [1,2,0,6,10,11,0,8,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171566 : Forces 13 101 12 [1,2,0,6,10,11,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259331⟩, True.intro⟩, True.intro⟩, step259332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259333 : Forces 13 101 13 [1,2,0,6,10,0,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259334 : Forces 13 101 13 [1,2,12,6,10,0,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351725 : Forces 13 101 14 [1,2,0,6,10,12,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351726 : Forces 13 101 14 [1,2,13,6,10,12,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351727 : Forces 13 101 14 [1,2,0,6,10,12,11,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259335 : Forces 13 101 13 [1,2,0,6,10,12,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step351725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259336 : Forces 13 101 13 [1,2,0,6,10,0,11,8,7,12,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step171567 : Forces 13 101 12 [1,2,0,6,10,0,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259334⟩, True.intro⟩, True.intro⟩, step259335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171568 : Forces 13 101 12 [1,2,0,6,10,0,0,8,7,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106211 : Forces 13 101 11 [1,2,0,6,10,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171565⟩, True.intro⟩, True.intro⟩, step171566⟩, step171567⟩, True.intro⟩, True.intro⟩, step171568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171569 : Forces 13 101 12 [1,2,0,6,0,10,0,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171570 : Forces 13 101 12 [1,2,11,6,0,10,0,8,7,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step259337 : Forces 13 101 13 [1,2,0,6,11,10,0,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259338 : Forces 13 101 13 [1,2,12,6,11,10,0,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259339 : Forces 13 101 13 [1,2,0,6,11,10,12,8,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step259340 : Forces 13 101 13 [1,2,0,6,11,10,0,8,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step171571 : Forces 13 101 12 [1,2,0,6,11,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259339⟩, True.intro⟩, True.intro⟩, step259340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259341 : Forces 13 101 13 [1,2,0,6,0,10,11,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259342 : Forces 13 101 13 [1,2,12,6,0,10,11,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351728 : Forces 13 101 14 [1,2,0,6,12,10,11,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351729 : Forces 13 101 14 [1,2,13,6,12,10,11,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351730 : Forces 13 101 14 [1,2,0,6,12,10,11,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step259343 : Forces 13 101 13 [1,2,0,6,12,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step351728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259344 : Forces 13 101 13 [1,2,0,6,0,10,11,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171572 : Forces 13 101 12 [1,2,0,6,0,10,11,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259342⟩, True.intro⟩, step259343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171573 : Forces 13 101 12 [1,2,0,6,0,10,0,8,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106212 : Forces 13 101 11 [1,2,0,6,0,10,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171570⟩, True.intro⟩, step171571⟩, True.intro⟩, step171572⟩, True.intro⟩, True.intro⟩, step171573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171574 : Forces 13 101 12 [1,2,0,6,0,0,10,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step171575 : Forces 13 101 12 [1,2,11,6,0,0,10,8,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step259345 : Forces 13 101 13 [1,2,0,6,11,0,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step259346 : Forces 13 101 13 [1,2,12,6,11,0,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step351731 : Forces 13 101 14 [1,2,0,6,11,12,10,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351732 : Forces 13 101 14 [1,2,13,6,11,12,10,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step351733 : Forces 13 101 14 [1,2,0,6,11,12,10,8,7,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step259347 : Forces 13 101 13 [1,2,0,6,11,12,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step351731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259348 : Forces 13 101 13 [1,2,0,6,11,0,10,8,7,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171576 : Forces 13 101 12 [1,2,0,6,11,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259346⟩, True.intro⟩, True.intro⟩, step259347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259349 : Forces 13 101 13 [1,2,0,6,0,11,10,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259350 : Forces 13 101 13 [1,2,12,6,0,11,10,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step259351 : Forces 13 101 13 [1,2,0,6,12,11,10,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259352 : Forces 13 101 13 [1,2,0,6,0,11,10,8,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171577 : Forces 13 101 12 [1,2,0,6,0,11,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step259349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259350⟩, True.intro⟩, step259351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171578 : Forces 13 101 12 [1,2,0,6,0,0,10,8,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106213 : Forces 13 101 11 [1,2,0,6,0,0,10,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step171574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171575⟩, True.intro⟩, step171576⟩, step171577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106214 : Forces 13 101 11 [1,2,0,6,0,0,0,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step54952 : Forces 13 101 10 [1,2,0,6,0,0,0,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step106209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106210⟩, True.intro⟩, step106211⟩, step106212⟩, step106213⟩, True.intro⟩, True.intro⟩, step106214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24494 : Forces 13 101 9 [1,2,0,6,0,0,0,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54952
  decide +kernel

theorem step24495 : Forces 13 101 9 [1,2,0,6,0,0,0,0,7,8,5,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step11043 : Forces 13 101 8 [1,2,0,6,0,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step24489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24490⟩, True.intro⟩, step24491⟩, step24492⟩, step24493⟩, step24494⟩, True.intro⟩, step24495⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
