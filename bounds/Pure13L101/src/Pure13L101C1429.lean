import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83510 : Forces 13 101 10 [1,4,0,0,0,0,0,7,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step83511 : Forces 13 101 10 [1,4,9,0,0,0,0,7,3,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229482689a58841842082102),(2857,p 0x1e6962108)] ?_
  decide +kernel

theorem step222919 : Forces 13 101 12 [1,4,0,9,0,0,0,7,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step222920 : Forces 13 101 12 [1,4,11,9,0,0,0,7,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154cf18a40a51852882942),(2,p 0x79a294a)] ?_
  decide +kernel

theorem step316444 : Forces 13 101 13 [1,4,0,9,11,0,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step316445 : Forces 13 101 13 [1,4,12,9,11,0,0,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step386012 : Forces 13 101 14 [1,4,0,9,11,12,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386013 : Forces 13 101 14 [1,4,13,9,11,12,0,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step386014 : Forces 13 101 14 [1,4,0,9,11,12,13,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step386015 : Forces 13 101 14 [1,4,0,9,11,12,0,7,3,13,6,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step316446 : Forces 13 101 13 [1,4,0,9,11,12,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386014⟩, True.intro⟩, True.intro⟩, step386015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316447 : Forces 13 101 13 [1,4,0,9,11,0,12,7,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c731431882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step316448 : Forces 13 101 13 [1,4,0,9,11,0,0,7,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222921 : Forces 13 101 12 [1,4,0,9,11,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316445⟩, True.intro⟩, True.intro⟩, step316446⟩, step316447⟩, True.intro⟩, True.intro⟩, step316448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316449 : Forces 13 101 13 [1,4,0,9,0,11,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step316450 : Forces 13 101 13 [1,4,12,9,0,11,0,7,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730f18a40a51852882942),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step386016 : Forces 13 101 14 [1,4,0,9,12,11,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386017 : Forces 13 101 14 [1,4,13,9,12,11,0,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step386018 : Forces 13 101 14 [1,4,0,9,12,11,13,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step386019 : Forces 13 101 14 [1,4,0,9,12,11,0,7,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316451 : Forces 13 101 13 [1,4,0,9,12,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386018⟩, True.intro⟩, True.intro⟩, step386019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386020 : Forces 13 101 14 [1,4,0,9,0,11,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386021 : Forces 13 101 14 [1,4,13,9,0,11,12,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step386022 : Forces 13 101 14 [1,4,0,9,13,11,12,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step386023 : Forces 13 101 14 [1,4,0,9,0,11,12,7,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316452 : Forces 13 101 13 [1,4,0,9,0,11,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386021⟩, True.intro⟩, step386022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316453 : Forces 13 101 13 [1,4,0,9,0,11,0,7,3,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222922 : Forces 13 101 12 [1,4,0,9,0,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316450⟩, True.intro⟩, step316451⟩, True.intro⟩, step316452⟩, True.intro⟩, True.intro⟩, step316453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316454 : Forces 13 101 13 [1,4,0,9,0,0,11,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step316455 : Forces 13 101 13 [1,4,12,9,0,0,11,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step316456 : Forces 13 101 13 [1,4,0,9,12,0,11,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step386024 : Forces 13 101 14 [1,4,0,9,0,12,11,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386025 : Forces 13 101 14 [1,4,13,9,0,12,11,7,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step423242 : Forces 13 101 15 [1,4,0,9,13,12,11,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423243 : Forces 13 101 15 [1,4,14,9,13,12,11,7,3,0,6,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step423244 : Forces 13 101 15 [1,4,0,9,13,12,11,7,3,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step386026 : Forces 13 101 14 [1,4,0,9,13,12,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386027 : Forces 13 101 14 [1,4,0,9,0,12,11,7,3,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step316457 : Forces 13 101 13 [1,4,0,9,0,12,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386025⟩, True.intro⟩, step386026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316458 : Forces 13 101 13 [1,4,0,9,0,0,11,7,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222923 : Forces 13 101 12 [1,4,0,9,0,0,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316455⟩, True.intro⟩, step316456⟩, step316457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222924 : Forces 13 101 12 [1,4,0,9,0,0,0,7,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step144505 : Forces 13 101 11 [1,4,0,9,0,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step222919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222920⟩, True.intro⟩, step222921⟩, step222922⟩, step222923⟩, True.intro⟩, True.intro⟩, step222924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83512 : Forces 13 101 10 [1,4,0,9,0,0,0,7,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step144505
  decide +kernel

theorem step222925 : Forces 13 101 12 [1,4,0,0,9,0,0,7,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step316459 : Forces 13 101 13 [1,4,11,0,9,0,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step316460 : Forces 13 101 13 [1,4,11,12,9,0,0,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step386028 : Forces 13 101 14 [1,4,11,0,9,12,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423245 : Forces 13 101 15 [1,4,11,13,9,12,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423246 : Forces 13 101 15 [1,4,11,13,9,12,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step423247 : Forces 13 101 15 [1,4,11,13,9,12,0,7,3,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step386029 : Forces 13 101 14 [1,4,11,13,9,12,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423246⟩, True.intro⟩, True.intro⟩, step423247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423248 : Forces 13 101 15 [1,4,11,0,9,12,13,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423249 : Forces 13 101 15 [1,4,11,14,9,12,13,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step423250 : Forces 13 101 15 [1,4,11,0,9,12,13,7,3,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step386030 : Forces 13 101 14 [1,4,11,0,9,12,13,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386031 : Forces 13 101 14 [1,4,11,0,9,12,0,7,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316461 : Forces 13 101 13 [1,4,11,0,9,12,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386029⟩, True.intro⟩, True.intro⟩, step386030⟩, True.intro⟩, True.intro⟩, step386031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386032 : Forces 13 101 14 [1,4,11,0,9,0,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step386033 : Forces 13 101 14 [1,4,11,13,9,0,12,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step386034 : Forces 13 101 14 [1,4,11,0,9,13,12,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step386035 : Forces 13 101 14 [1,4,11,0,9,0,12,7,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316462 : Forces 13 101 13 [1,4,11,0,9,0,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386033⟩, True.intro⟩, step386034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316463 : Forces 13 101 13 [1,4,11,0,9,0,0,7,3,12,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222926 : Forces 13 101 12 [1,4,11,0,9,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316460⟩, True.intro⟩, step316461⟩, step316462⟩, True.intro⟩, True.intro⟩, step316463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316464 : Forces 13 101 13 [1,4,0,11,9,0,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step316465 : Forces 13 101 13 [1,4,12,11,9,0,0,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step386036 : Forces 13 101 14 [1,4,0,11,9,12,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423251 : Forces 13 101 15 [1,4,13,11,9,12,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423252 : Forces 13 101 15 [1,4,13,11,9,12,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step423253 : Forces 13 101 15 [1,4,13,11,9,12,0,7,3,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step386037 : Forces 13 101 14 [1,4,13,11,9,12,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423252⟩, True.intro⟩, True.intro⟩, step423253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386038 : Forces 13 101 14 [1,4,0,11,9,12,13,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step386039 : Forces 13 101 14 [1,4,0,11,9,12,0,7,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316466 : Forces 13 101 13 [1,4,0,11,9,12,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386038⟩, True.intro⟩, True.intro⟩, step386039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386040 : Forces 13 101 14 [1,4,0,11,9,0,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step386041 : Forces 13 101 14 [1,4,13,11,9,0,12,7,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c83143188),(2,p 0x318c)] ?_
  decide +kernel

theorem step386042 : Forces 13 101 14 [1,4,0,11,9,13,12,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step386043 : Forces 13 101 14 [1,4,0,11,9,0,12,7,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316467 : Forces 13 101 13 [1,4,0,11,9,0,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386041⟩, True.intro⟩, True.intro⟩, step386042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316468 : Forces 13 101 13 [1,4,0,11,9,0,0,7,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222927 : Forces 13 101 12 [1,4,0,11,9,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316465⟩, True.intro⟩, True.intro⟩, step316466⟩, step316467⟩, True.intro⟩, True.intro⟩, step316468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316469 : Forces 13 101 13 [1,4,0,0,9,11,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386044 : Forces 13 101 14 [1,4,12,0,9,11,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423254 : Forces 13 101 15 [1,4,12,13,9,11,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423255 : Forces 13 101 15 [1,4,12,13,9,11,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step423256 : Forces 13 101 15 [1,4,12,13,9,11,0,7,3,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step386045 : Forces 13 101 14 [1,4,12,13,9,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423255⟩, True.intro⟩, True.intro⟩, step423256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386046 : Forces 13 101 14 [1,4,12,0,9,11,13,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step386047 : Forces 13 101 14 [1,4,12,0,9,11,0,7,3,13,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step316470 : Forces 13 101 13 [1,4,12,0,9,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386045⟩, True.intro⟩, True.intro⟩, step386046⟩, True.intro⟩, True.intro⟩, step386047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386048 : Forces 13 101 14 [1,4,0,12,9,11,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423257 : Forces 13 101 15 [1,4,13,12,9,11,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423258 : Forces 13 101 15 [1,4,13,12,9,11,14,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423259 : Forces 13 101 15 [1,4,13,12,9,11,0,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step386049 : Forces 13 101 14 [1,4,13,12,9,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423258⟩, True.intro⟩, True.intro⟩, step423259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386050 : Forces 13 101 14 [1,4,0,12,9,11,13,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step386051 : Forces 13 101 14 [1,4,0,12,9,11,0,7,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316471 : Forces 13 101 13 [1,4,0,12,9,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386050⟩, True.intro⟩, True.intro⟩, step386051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386052 : Forces 13 101 14 [1,4,0,0,9,11,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step423260 : Forces 13 101 15 [1,4,13,0,9,11,12,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423261 : Forces 13 101 15 [1,4,13,14,9,11,12,7,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step423262 : Forces 13 101 15 [1,4,13,0,9,11,12,7,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step386053 : Forces 13 101 14 [1,4,13,0,9,11,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386054 : Forces 13 101 14 [1,4,0,13,9,11,12,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step386055 : Forces 13 101 14 [1,4,0,0,9,11,12,7,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316472 : Forces 13 101 13 [1,4,0,0,9,11,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386053⟩, step386054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316473 : Forces 13 101 13 [1,4,0,0,9,11,0,7,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222928 : Forces 13 101 12 [1,4,0,0,9,11,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316470⟩, step316471⟩, True.intro⟩, True.intro⟩, step316472⟩, True.intro⟩, True.intro⟩, step316473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316474 : Forces 13 101 13 [1,4,0,0,9,0,11,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step386056 : Forces 13 101 14 [1,4,12,0,9,0,11,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step386057 : Forces 13 101 14 [1,4,12,13,9,0,11,7,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c83143188),(2,p 0x318c)] ?_
  decide +kernel

theorem step423263 : Forces 13 101 15 [1,4,12,0,9,13,11,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423264 : Forces 13 101 15 [1,4,12,14,9,13,11,7,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step423265 : Forces 13 101 15 [1,4,12,0,9,13,11,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step386058 : Forces 13 101 14 [1,4,12,0,9,13,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386059 : Forces 13 101 14 [1,4,12,0,9,0,11,7,3,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step316475 : Forces 13 101 13 [1,4,12,0,9,0,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386057⟩, True.intro⟩, step386058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316476 : Forces 13 101 13 [1,4,0,12,9,0,11,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step316477 : Forces 13 101 13 [1,4,0,0,9,12,11,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step316478 : Forces 13 101 13 [1,4,0,0,9,0,11,7,3,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step222929 : Forces 13 101 12 [1,4,0,0,9,0,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316475⟩, step316476⟩, True.intro⟩, step316477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222930 : Forces 13 101 12 [1,4,0,0,9,0,0,7,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step144506 : Forces 13 101 11 [1,4,0,0,9,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step222925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222926⟩, step222927⟩, True.intro⟩, step222928⟩, step222929⟩, True.intro⟩, True.intro⟩, step222930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83513 : Forces 13 101 10 [1,4,0,0,9,0,0,7,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step144506
  decide +kernel

theorem step222931 : Forces 13 101 12 [1,4,0,0,0,9,0,7,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step316479 : Forces 13 101 13 [1,4,11,0,0,9,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step386060 : Forces 13 101 14 [1,4,11,12,0,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423266 : Forces 13 101 15 [1,4,11,12,13,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423267 : Forces 13 101 15 [1,4,11,12,13,9,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step423268 : Forces 13 101 15 [1,4,11,12,13,9,0,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step386061 : Forces 13 101 14 [1,4,11,12,13,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423267⟩, True.intro⟩, True.intro⟩, step423268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386062 : Forces 13 101 14 [1,4,11,12,0,9,13,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386063 : Forces 13 101 14 [1,4,11,12,0,9,0,7,3,13,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316480 : Forces 13 101 13 [1,4,11,12,0,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386061⟩, True.intro⟩, step386062⟩, True.intro⟩, True.intro⟩, step386063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386064 : Forces 13 101 14 [1,4,11,0,12,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423269 : Forces 13 101 15 [1,4,11,13,12,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423270 : Forces 13 101 15 [1,4,11,13,12,9,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step423271 : Forces 13 101 15 [1,4,11,13,12,9,0,7,3,14,6,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step386065 : Forces 13 101 14 [1,4,11,13,12,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423270⟩, True.intro⟩, True.intro⟩, step423271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423272 : Forces 13 101 15 [1,4,11,0,12,9,13,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423273 : Forces 13 101 15 [1,4,11,14,12,9,13,7,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step423274 : Forces 13 101 15 [1,4,11,0,12,9,13,7,3,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step386066 : Forces 13 101 14 [1,4,11,0,12,9,13,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386067 : Forces 13 101 14 [1,4,11,0,12,9,0,7,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316481 : Forces 13 101 13 [1,4,11,0,12,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386065⟩, True.intro⟩, True.intro⟩, step386066⟩, True.intro⟩, True.intro⟩, step386067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386068 : Forces 13 101 14 [1,4,11,0,0,9,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step386069 : Forces 13 101 14 [1,4,11,13,0,9,12,7,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step386070 : Forces 13 101 14 [1,4,11,0,13,9,12,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step386071 : Forces 13 101 14 [1,4,11,0,0,9,12,7,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316482 : Forces 13 101 13 [1,4,11,0,0,9,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386069⟩, step386070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316483 : Forces 13 101 13 [1,4,11,0,0,9,0,7,3,12,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222932 : Forces 13 101 12 [1,4,11,0,0,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316480⟩, step316481⟩, True.intro⟩, step316482⟩, True.intro⟩, True.intro⟩, step316483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316484 : Forces 13 101 13 [1,4,0,11,0,9,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step386072 : Forces 13 101 14 [1,4,12,11,0,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423275 : Forces 13 101 15 [1,4,12,11,13,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423276 : Forces 13 101 15 [1,4,12,11,13,9,14,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step423277 : Forces 13 101 15 [1,4,12,11,13,9,0,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step386073 : Forces 13 101 14 [1,4,12,11,13,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423276⟩, True.intro⟩, True.intro⟩, step423277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386074 : Forces 13 101 14 [1,4,12,11,0,9,13,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step386075 : Forces 13 101 14 [1,4,12,11,0,9,0,7,3,13,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step316485 : Forces 13 101 13 [1,4,12,11,0,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386073⟩, True.intro⟩, step386074⟩, True.intro⟩, True.intro⟩, step386075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386076 : Forces 13 101 14 [1,4,0,11,12,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423278 : Forces 13 101 15 [1,4,13,11,12,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423279 : Forces 13 101 15 [1,4,13,11,12,9,14,7,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step423280 : Forces 13 101 15 [1,4,13,11,12,9,0,7,3,14,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step386077 : Forces 13 101 14 [1,4,13,11,12,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423279⟩, True.intro⟩, True.intro⟩, step423280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386078 : Forces 13 101 14 [1,4,0,11,12,9,13,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step386079 : Forces 13 101 14 [1,4,0,11,12,9,0,7,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316486 : Forces 13 101 13 [1,4,0,11,12,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386078⟩, True.intro⟩, True.intro⟩, step386079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386080 : Forces 13 101 14 [1,4,0,11,0,9,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step386081 : Forces 13 101 14 [1,4,13,11,0,9,12,7,3,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step386082 : Forces 13 101 14 [1,4,0,11,13,9,12,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step386083 : Forces 13 101 14 [1,4,0,11,0,9,12,7,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316487 : Forces 13 101 13 [1,4,0,11,0,9,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386081⟩, True.intro⟩, step386082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316488 : Forces 13 101 13 [1,4,0,11,0,9,0,7,3,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222933 : Forces 13 101 12 [1,4,0,11,0,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316485⟩, True.intro⟩, step316486⟩, True.intro⟩, step316487⟩, True.intro⟩, True.intro⟩, step316488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316489 : Forces 13 101 13 [1,4,0,0,11,9,0,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386084 : Forces 13 101 14 [1,4,12,0,11,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423281 : Forces 13 101 15 [1,4,12,13,11,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423282 : Forces 13 101 15 [1,4,12,13,11,9,14,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step423283 : Forces 13 101 15 [1,4,12,13,11,9,0,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step386085 : Forces 13 101 14 [1,4,12,13,11,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423282⟩, True.intro⟩, True.intro⟩, step423283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386086 : Forces 13 101 14 [1,4,12,0,11,9,13,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step386087 : Forces 13 101 14 [1,4,12,0,11,9,0,7,3,13,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step316490 : Forces 13 101 13 [1,4,12,0,11,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386085⟩, True.intro⟩, True.intro⟩, step386086⟩, True.intro⟩, True.intro⟩, step386087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386088 : Forces 13 101 14 [1,4,0,12,11,9,0,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423284 : Forces 13 101 15 [1,4,13,12,11,9,0,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423285 : Forces 13 101 15 [1,4,13,12,11,9,14,7,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step423286 : Forces 13 101 15 [1,4,13,12,11,9,0,7,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step386089 : Forces 13 101 14 [1,4,13,12,11,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423285⟩, True.intro⟩, True.intro⟩, step423286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386090 : Forces 13 101 14 [1,4,0,12,11,9,13,7,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step386091 : Forces 13 101 14 [1,4,0,12,11,9,0,7,3,13,6,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step316491 : Forces 13 101 13 [1,4,0,12,11,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386090⟩, True.intro⟩, True.intro⟩, step386091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386092 : Forces 13 101 14 [1,4,0,0,11,9,12,7,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step423287 : Forces 13 101 15 [1,4,13,0,11,9,12,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423288 : Forces 13 101 15 [1,4,13,14,11,9,12,7,3,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step423289 : Forces 13 101 15 [1,4,13,0,11,9,12,7,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step386093 : Forces 13 101 14 [1,4,13,0,11,9,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423290 : Forces 13 101 15 [1,4,0,13,11,9,12,7,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423291 : Forces 13 101 15 [1,4,14,13,11,9,12,7,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423292 : Forces 13 101 15 [1,4,0,13,11,9,12,7,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step386094 : Forces 13 101 14 [1,4,0,13,11,9,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step423290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386095 : Forces 13 101 14 [1,4,0,0,11,9,12,7,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316492 : Forces 13 101 13 [1,4,0,0,11,9,12,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step386092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386093⟩, step386094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316493 : Forces 13 101 13 [1,4,0,0,11,9,0,7,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222934 : Forces 13 101 12 [1,4,0,0,11,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316490⟩, step316491⟩, True.intro⟩, True.intro⟩, step316492⟩, True.intro⟩, True.intro⟩, step316493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316494 : Forces 13 101 13 [1,4,0,0,0,9,11,7,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step316495 : Forces 13 101 13 [1,4,12,0,0,9,11,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68841842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step316496 : Forces 13 101 13 [1,4,0,12,0,9,11,7,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629231481e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step316497 : Forces 13 101 13 [1,4,0,0,12,9,11,7,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step316498 : Forces 13 101 13 [1,4,0,0,0,9,11,7,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222935 : Forces 13 101 12 [1,4,0,0,0,9,11,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step316494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316495⟩, step316496⟩, step316497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222936 : Forces 13 101 12 [1,4,0,0,0,9,0,7,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step144507 : Forces 13 101 11 [1,4,0,0,0,9,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step222931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222932⟩, step222933⟩, step222934⟩, True.intro⟩, step222935⟩, True.intro⟩, True.intro⟩, step222936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83514 : Forces 13 101 10 [1,4,0,0,0,9,0,7,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step144507
  decide +kernel

theorem step83515 : Forces 13 101 10 [1,4,0,0,0,0,9,7,3,0,6,2] [] Required := by
  refine priced 10001 [(455,p 0x326292314818a3934cd2c518828c2),(454,p 0x326292314814a3933cd2c418820c2),(2727,p 0x1a59218c6)] ?_
  decide +kernel

theorem step83516 : Forces 13 101 10 [1,4,0,0,0,0,0,7,3,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step40095 : Forces 13 101 9 [1,4,0,0,0,0,0,7,3,0,6,2] [] Required := by
  refine splitGap ?_ step83510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83511⟩, step83512⟩, step83513⟩, step83514⟩, step83515⟩, True.intro⟩, True.intro⟩, step83516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18050 : Forces 13 101 8 [1,4,0,0,0,0,0,7,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40095
  decide +kernel

theorem step18051 : Forces 13 101 8 [1,4,0,0,0,0,0,0,3,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step3190 : Forces 13 101 6 [1,0,4,0,0,0,0,0,3,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

end Pure13L101
