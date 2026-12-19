import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step159056 : Forces 13 101 11 [3,1,0,9,5,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step159057 : Forces 13 101 11 [3,1,10,9,5,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step243013 : Forces 13 101 12 [3,1,0,9,5,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243014 : Forces 13 101 12 [3,1,11,9,5,10,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338736 : Forces 13 101 13 [3,1,0,9,5,10,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338737 : Forces 13 101 13 [3,1,12,9,5,10,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step398297 : Forces 13 101 14 [3,1,0,9,5,10,11,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398298 : Forces 13 101 14 [3,1,13,9,5,10,11,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step398299 : Forces 13 101 14 [3,1,0,9,5,10,11,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338738 : Forces 13 101 13 [3,1,0,9,5,10,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step398297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398300 : Forces 13 101 14 [3,1,0,9,5,10,11,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398301 : Forces 13 101 14 [3,1,13,9,5,10,11,0,7,12,6,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step398302 : Forces 13 101 14 [3,1,0,9,5,10,11,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step338739 : Forces 13 101 13 [3,1,0,9,5,10,11,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step398300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243015 : Forces 13 101 12 [3,1,0,9,5,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338738⟩, True.intro⟩, step338739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338740 : Forces 13 101 13 [3,1,0,9,5,10,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338741 : Forces 13 101 13 [3,1,12,9,5,10,0,11,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398303 : Forces 13 101 14 [3,1,0,9,5,10,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398304 : Forces 13 101 14 [3,1,13,9,5,10,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step448976 : Forces 13 101 17 [3,1,0,9,5,10,12,11,7,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448977 : Forces 13 101 17 [3,1,16,9,5,10,12,11,7,13,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step443536 : Forces 13 101 16 [3,1,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine splitGap ?_ step448976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429955 : Forces 13 101 15 [3,1,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine advance 4 6 ?_ step443536
  decide +kernel

theorem step398305 : Forces 13 101 14 [3,1,0,9,5,10,12,11,7,13,6,2] [] Required := by
  refine advance 3 5 ?_ step429955
  decide +kernel

theorem step338742 : Forces 13 101 13 [3,1,0,9,5,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step398303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338743 : Forces 13 101 13 [3,1,0,9,5,10,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243016 : Forces 13 101 12 [3,1,0,9,5,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338742⟩, True.intro⟩, True.intro⟩, step338743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243017 : Forces 13 101 12 [3,1,0,9,5,10,0,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step159058 : Forces 13 101 11 [3,1,0,9,5,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243015⟩, step243016⟩, True.intro⟩, step243017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243018 : Forces 13 101 12 [3,1,0,9,5,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step243019 : Forces 13 101 12 [3,1,11,9,5,0,10,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338744 : Forces 13 101 13 [3,1,0,9,5,11,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338745 : Forces 13 101 13 [3,1,12,9,5,11,10,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step398306 : Forces 13 101 14 [3,1,0,9,5,11,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398307 : Forces 13 101 14 [3,1,13,9,5,11,10,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step398308 : Forces 13 101 14 [3,1,0,9,5,11,10,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338746 : Forces 13 101 13 [3,1,0,9,5,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step398306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338747 : Forces 13 101 13 [3,1,0,9,5,11,10,0,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step243020 : Forces 13 101 12 [3,1,0,9,5,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338746⟩, True.intro⟩, step338747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338748 : Forces 13 101 13 [3,1,0,9,5,0,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338749 : Forces 13 101 13 [3,1,12,9,5,0,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step398309 : Forces 13 101 14 [3,1,0,9,5,12,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398310 : Forces 13 101 14 [3,1,13,9,5,12,10,11,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step398311 : Forces 13 101 14 [3,1,0,9,5,12,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338750 : Forces 13 101 13 [3,1,0,9,5,12,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step398309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338751 : Forces 13 101 13 [3,1,0,9,5,0,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243021 : Forces 13 101 12 [3,1,0,9,5,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338749⟩, True.intro⟩, True.intro⟩, step338750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338752 : Forces 13 101 13 [3,1,0,9,5,0,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338753 : Forces 13 101 13 [3,1,12,9,5,0,10,0,7,11,6,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step338754 : Forces 13 101 13 [3,1,0,9,5,12,10,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338755 : Forces 13 101 13 [3,1,0,9,5,0,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243022 : Forces 13 101 12 [3,1,0,9,5,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step338752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338753⟩, True.intro⟩, True.intro⟩, step338754⟩, True.intro⟩, step338755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159059 : Forces 13 101 11 [3,1,0,9,5,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243019⟩, True.intro⟩, True.intro⟩, step243020⟩, True.intro⟩, step243021⟩, True.intro⟩, step243022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243023 : Forces 13 101 12 [3,1,0,9,5,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step243024 : Forces 13 101 12 [3,1,11,9,5,0,0,10,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step338756 : Forces 13 101 13 [3,1,0,9,5,11,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338757 : Forces 13 101 13 [3,1,12,9,5,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398312 : Forces 13 101 14 [3,1,0,9,5,11,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398313 : Forces 13 101 14 [3,1,13,9,5,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398314 : Forces 13 101 14 [3,1,0,9,5,11,12,10,7,13,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step338758 : Forces 13 101 13 [3,1,0,9,5,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step398312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338759 : Forces 13 101 13 [3,1,0,9,5,11,0,10,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step243025 : Forces 13 101 12 [3,1,0,9,5,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338758⟩, True.intro⟩, True.intro⟩, step338759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338760 : Forces 13 101 13 [3,1,0,9,5,0,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338761 : Forces 13 101 13 [3,1,12,9,5,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step338762 : Forces 13 101 13 [3,1,0,9,5,12,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step338763 : Forces 13 101 13 [3,1,0,9,5,0,11,10,7,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step243026 : Forces 13 101 12 [3,1,0,9,5,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338761⟩, True.intro⟩, True.intro⟩, step338762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243027 : Forces 13 101 12 [3,1,0,9,5,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159060 : Forces 13 101 11 [3,1,0,9,5,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243024⟩, True.intro⟩, True.intro⟩, step243025⟩, step243026⟩, True.intro⟩, True.intro⟩, step243027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243028 : Forces 13 101 12 [3,1,0,9,5,0,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step243029 : Forces 13 101 12 [3,1,11,9,5,0,0,0,7,10,6,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step243030 : Forces 13 101 12 [3,1,0,9,5,11,0,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step338764 : Forces 13 101 13 [3,1,0,9,5,0,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338765 : Forces 13 101 13 [3,1,12,9,5,0,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step338766 : Forces 13 101 13 [3,1,0,9,5,12,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step338767 : Forces 13 101 13 [3,1,0,9,5,0,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step243031 : Forces 13 101 12 [3,1,0,9,5,0,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step338764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338765⟩, True.intro⟩, True.intro⟩, step338766⟩, True.intro⟩, step338767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243032 : Forces 13 101 12 [3,1,0,9,5,0,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159061 : Forces 13 101 11 [3,1,0,9,5,0,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243029⟩, True.intro⟩, True.intro⟩, step243030⟩, step243031⟩, step243032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94719 : Forces 13 101 10 [3,1,0,9,5,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159057⟩, True.intro⟩, True.intro⟩, step159058⟩, step159059⟩, step159060⟩, True.intro⟩, step159061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159062 : Forces 13 101 11 [3,1,0,0,5,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step159063 : Forces 13 101 11 [3,1,10,0,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243033 : Forces 13 101 12 [3,1,0,10,5,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243034 : Forces 13 101 12 [3,1,11,10,5,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338768 : Forces 13 101 13 [3,1,0,10,5,9,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338769 : Forces 13 101 13 [3,1,12,10,5,9,11,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step398315 : Forces 13 101 14 [3,1,0,10,5,9,11,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398316 : Forces 13 101 14 [3,1,13,10,5,9,11,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step398317 : Forces 13 101 14 [3,1,0,10,5,9,11,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338770 : Forces 13 101 13 [3,1,0,10,5,9,11,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step398315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338771 : Forces 13 101 13 [3,1,0,10,5,9,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step243035 : Forces 13 101 12 [3,1,0,10,5,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338770⟩, True.intro⟩, step338771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338772 : Forces 13 101 13 [3,1,0,10,5,9,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338773 : Forces 13 101 13 [3,1,12,10,5,9,0,11,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398318 : Forces 13 101 14 [3,1,0,10,5,9,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398319 : Forces 13 101 14 [3,1,13,10,5,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step398320 : Forces 13 101 14 [3,1,0,10,5,9,12,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338774 : Forces 13 101 13 [3,1,0,10,5,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step398318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338775 : Forces 13 101 13 [3,1,0,10,5,9,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243036 : Forces 13 101 12 [3,1,0,10,5,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338774⟩, True.intro⟩, True.intro⟩, step338775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243037 : Forces 13 101 12 [3,1,0,10,5,9,0,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step159064 : Forces 13 101 11 [3,1,0,10,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243035⟩, step243036⟩, True.intro⟩, step243037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243038 : Forces 13 101 12 [3,1,0,0,5,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step398321 : Forces 13 101 14 [3,1,11,0,5,9,10,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step398322 : Forces 13 101 14 [3,1,11,13,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step448978 : Forces 13 101 17 [3,1,11,0,5,9,10,13,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448979 : Forces 13 101 17 [3,1,11,16,5,9,10,13,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step448980 : Forces 13 101 17 [3,1,11,0,5,9,10,13,7,16,6,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step443537 : Forces 13 101 16 [3,1,11,0,5,9,10,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step448978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429956 : Forces 13 101 15 [3,1,11,0,5,9,10,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443537
  decide +kernel

theorem step398323 : Forces 13 101 14 [3,1,11,0,5,9,10,13,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step429956
  decide +kernel

theorem step398324 : Forces 13 101 14 [3,1,11,0,5,9,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step338776 : Forces 13 101 13 [3,1,11,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step398321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398323⟩, True.intro⟩, step398324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243039 : Forces 13 101 12 [3,1,11,0,5,9,10,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338776
  decide +kernel

theorem step338777 : Forces 13 101 13 [3,1,0,11,5,9,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338778 : Forces 13 101 13 [3,1,12,11,5,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step338779 : Forces 13 101 13 [3,1,0,11,5,9,10,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step338780 : Forces 13 101 13 [3,1,0,11,5,9,10,0,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step243040 : Forces 13 101 12 [3,1,0,11,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338779⟩, True.intro⟩, step338780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338781 : Forces 13 101 13 [3,1,0,0,5,9,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443538 : Forces 13 101 16 [3,1,12,0,5,9,10,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443539 : Forces 13 101 16 [3,1,12,15,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step443540 : Forces 13 101 16 [3,1,12,0,5,9,10,11,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step429957 : Forces 13 101 15 [3,1,12,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step443538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398325 : Forces 13 101 14 [3,1,12,0,5,9,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step429957
  decide +kernel

theorem step338782 : Forces 13 101 13 [3,1,12,0,5,9,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step398325
  decide +kernel

theorem step398326 : Forces 13 101 14 [3,1,0,12,5,9,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398327 : Forces 13 101 14 [3,1,13,12,5,9,10,11,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step398328 : Forces 13 101 14 [3,1,0,12,5,9,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338783 : Forces 13 101 13 [3,1,0,12,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step398326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338784 : Forces 13 101 13 [3,1,0,0,5,9,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243041 : Forces 13 101 12 [3,1,0,0,5,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338782⟩, step338783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243042 : Forces 13 101 12 [3,1,0,0,5,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step159065 : Forces 13 101 11 [3,1,0,0,5,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243039⟩, step243040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243041⟩, True.intro⟩, step243042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243043 : Forces 13 101 12 [3,1,0,0,5,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243044 : Forces 13 101 12 [3,1,11,0,5,9,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step338785 : Forces 13 101 13 [3,1,0,11,5,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338786 : Forces 13 101 13 [3,1,12,11,5,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step398329 : Forces 13 101 14 [3,1,0,11,5,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398330 : Forces 13 101 14 [3,1,13,11,5,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398331 : Forces 13 101 14 [3,1,0,11,5,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338787 : Forces 13 101 13 [3,1,0,11,5,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step398329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338788 : Forces 13 101 13 [3,1,0,11,5,9,0,10,7,12,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step243045 : Forces 13 101 12 [3,1,0,11,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338787⟩, True.intro⟩, True.intro⟩, step338788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338789 : Forces 13 101 13 [3,1,0,0,5,9,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443541 : Forces 13 101 16 [3,1,12,0,5,9,11,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443542 : Forces 13 101 16 [3,1,12,15,5,9,11,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step443543 : Forces 13 101 16 [3,1,12,0,5,9,11,10,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step429958 : Forces 13 101 15 [3,1,12,0,5,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step443541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398332 : Forces 13 101 14 [3,1,12,0,5,9,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step429958
  decide +kernel

theorem step338790 : Forces 13 101 13 [3,1,12,0,5,9,11,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step398332
  decide +kernel

theorem step338791 : Forces 13 101 13 [3,1,0,12,5,9,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338792 : Forces 13 101 13 [3,1,0,0,5,9,11,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step243046 : Forces 13 101 12 [3,1,0,0,5,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338790⟩, step338791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243047 : Forces 13 101 12 [3,1,0,0,5,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159066 : Forces 13 101 11 [3,1,0,0,5,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243044⟩, step243045⟩, True.intro⟩, True.intro⟩, step243046⟩, True.intro⟩, True.intro⟩, step243047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243048 : Forces 13 101 12 [3,1,0,0,5,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step243049 : Forces 13 101 12 [3,1,11,0,5,9,0,0,7,10,6,2] [] Required := by
  refine priced 5000 [(263,p 0x2a88e730739468a41852082902),(1316,p 0x134473982908)] ?_
  decide +kernel

theorem step243050 : Forces 13 101 12 [3,1,0,11,5,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step243051 : Forces 13 101 12 [3,1,0,0,5,9,11,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step243052 : Forces 13 101 12 [3,1,0,0,5,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159067 : Forces 13 101 11 [3,1,0,0,5,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243049⟩, step243050⟩, True.intro⟩, True.intro⟩, step243051⟩, step243052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94720 : Forces 13 101 10 [3,1,0,0,5,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159063⟩, step159064⟩, True.intro⟩, True.intro⟩, step159065⟩, step159066⟩, True.intro⟩, step159067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159068 : Forces 13 101 11 [3,1,0,0,5,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step338793 : Forces 13 101 13 [3,1,10,0,5,0,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step338794 : Forces 13 101 13 [3,1,10,12,5,0,9,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step398333 : Forces 13 101 14 [3,1,10,0,5,12,9,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step398334 : Forces 13 101 14 [3,1,10,13,5,12,9,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x19314926420e),(5000,p 0x4210)] ?_
  decide +kernel

theorem step443544 : Forces 13 101 16 [3,1,10,0,5,12,9,13,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443545 : Forces 13 101 16 [3,1,10,15,5,12,9,13,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step443546 : Forces 13 101 16 [3,1,10,0,5,12,9,13,7,15,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step429959 : Forces 13 101 15 [3,1,10,0,5,12,9,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step443544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398335 : Forces 13 101 14 [3,1,10,0,5,12,9,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429959
  decide +kernel

theorem step398336 : Forces 13 101 14 [3,1,10,0,5,12,9,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step338795 : Forces 13 101 13 [3,1,10,0,5,12,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step398333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398335⟩, True.intro⟩, step398336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398337 : Forces 13 101 14 [3,1,10,0,5,0,9,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398338 : Forces 13 101 14 [3,1,10,13,5,0,9,12,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443547 : Forces 13 101 16 [3,1,10,0,5,13,9,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443548 : Forces 13 101 16 [3,1,10,15,5,13,9,12,7,0,6,2] [] Required := by
  refine collision 0 5 5 8 34 ?_
  decide +kernel

theorem step443549 : Forces 13 101 16 [3,1,10,0,5,13,9,12,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step429960 : Forces 13 101 15 [3,1,10,0,5,13,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step443547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398339 : Forces 13 101 14 [3,1,10,0,5,13,9,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429960
  decide +kernel

theorem step398340 : Forces 13 101 14 [3,1,10,0,5,0,9,12,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338796 : Forces 13 101 13 [3,1,10,0,5,0,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step398337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398338⟩, True.intro⟩, step398339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398341 : Forces 13 101 14 [3,1,10,0,5,0,9,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step398342 : Forces 13 101 14 [3,1,10,13,5,0,9,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step398343 : Forces 13 101 14 [3,1,10,0,5,13,9,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step398344 : Forces 13 101 14 [3,1,10,0,5,0,9,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step338797 : Forces 13 101 13 [3,1,10,0,5,0,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step398341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398342⟩, True.intro⟩, step398343⟩, True.intro⟩, step398344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243053 : Forces 13 101 12 [3,1,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338794⟩, True.intro⟩, step338795⟩, True.intro⟩, step338796⟩, True.intro⟩, step338797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159069 : Forces 13 101 11 [3,1,10,0,5,0,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step243053
  decide +kernel

theorem step243054 : Forces 13 101 12 [3,1,0,10,5,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step243055 : Forces 13 101 12 [3,1,11,10,5,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338798 : Forces 13 101 13 [3,1,0,10,5,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338799 : Forces 13 101 13 [3,1,12,10,5,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398345 : Forces 13 101 14 [3,1,0,10,5,11,9,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398346 : Forces 13 101 14 [3,1,13,10,5,11,9,12,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step398347 : Forces 13 101 14 [3,1,0,10,5,11,9,12,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338800 : Forces 13 101 13 [3,1,0,10,5,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step398345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338801 : Forces 13 101 13 [3,1,0,10,5,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step243056 : Forces 13 101 12 [3,1,0,10,5,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338800⟩, True.intro⟩, step338801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338802 : Forces 13 101 13 [3,1,0,10,5,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338803 : Forces 13 101 13 [3,1,12,10,5,0,9,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step338804 : Forces 13 101 13 [3,1,0,10,5,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338805 : Forces 13 101 13 [3,1,0,10,5,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243057 : Forces 13 101 12 [3,1,0,10,5,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338803⟩, True.intro⟩, True.intro⟩, step338804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338806 : Forces 13 101 13 [3,1,0,10,5,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338807 : Forces 13 101 13 [3,1,12,10,5,0,9,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step338808 : Forces 13 101 13 [3,1,0,10,5,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338809 : Forces 13 101 13 [3,1,0,10,5,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243058 : Forces 13 101 12 [3,1,0,10,5,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step338806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338807⟩, True.intro⟩, True.intro⟩, step338808⟩, True.intro⟩, step338809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159070 : Forces 13 101 11 [3,1,0,10,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243055⟩, True.intro⟩, True.intro⟩, step243056⟩, True.intro⟩, step243057⟩, True.intro⟩, step243058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243059 : Forces 13 101 12 [3,1,0,0,5,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243060 : Forces 13 101 12 [3,1,11,0,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338810 : Forces 13 101 13 [3,1,0,11,5,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338811 : Forces 13 101 13 [3,1,12,11,5,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step338812 : Forces 13 101 13 [3,1,0,11,5,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step338813 : Forces 13 101 13 [3,1,0,11,5,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step243061 : Forces 13 101 12 [3,1,0,11,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step338810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338812⟩, True.intro⟩, step338813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338814 : Forces 13 101 13 [3,1,0,0,5,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429961 : Forces 13 101 15 [3,1,12,0,5,10,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429962 : Forces 13 101 15 [3,1,12,14,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step429963 : Forces 13 101 15 [3,1,12,0,5,10,9,11,7,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step398348 : Forces 13 101 14 [3,1,12,0,5,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step429961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338815 : Forces 13 101 13 [3,1,12,0,5,10,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step398348
  decide +kernel

theorem step338816 : Forces 13 101 13 [3,1,0,12,5,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338817 : Forces 13 101 13 [3,1,0,0,5,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243062 : Forces 13 101 12 [3,1,0,0,5,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step338814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338815⟩, step338816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243063 : Forces 13 101 12 [3,1,0,0,5,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step159071 : Forces 13 101 11 [3,1,0,0,5,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243060⟩, step243061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243062⟩, True.intro⟩, step243063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243064 : Forces 13 101 12 [3,1,0,0,5,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398349 : Forces 13 101 14 [3,1,11,0,5,0,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429964 : Forces 13 101 15 [3,1,11,13,5,0,9,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429965 : Forces 13 101 15 [3,1,11,13,5,14,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step429966 : Forces 13 101 15 [3,1,11,13,5,0,9,10,7,14,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step398350 : Forces 13 101 14 [3,1,11,13,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step429964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429967 : Forces 13 101 15 [3,1,11,0,5,13,9,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429968 : Forces 13 101 15 [3,1,11,14,5,13,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step429969 : Forces 13 101 15 [3,1,11,0,5,13,9,10,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step398351 : Forces 13 101 14 [3,1,11,0,5,13,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step429967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398352 : Forces 13 101 14 [3,1,11,0,5,0,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338818 : Forces 13 101 13 [3,1,11,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step398349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398350⟩, True.intro⟩, step398351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243065 : Forces 13 101 12 [3,1,11,0,5,0,9,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338818
  decide +kernel

theorem step338819 : Forces 13 101 13 [3,1,0,11,5,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338820 : Forces 13 101 13 [3,1,12,11,5,0,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step338821 : Forces 13 101 13 [3,1,0,11,5,12,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step338822 : Forces 13 101 13 [3,1,0,11,5,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243066 : Forces 13 101 12 [3,1,0,11,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338820⟩, True.intro⟩, True.intro⟩, step338821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338823 : Forces 13 101 13 [3,1,0,0,5,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338824 : Forces 13 101 13 [3,1,12,0,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338825 : Forces 13 101 13 [3,1,0,12,5,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338826 : Forces 13 101 13 [3,1,0,0,5,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step243067 : Forces 13 101 12 [3,1,0,0,5,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step338823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338824⟩, step338825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243068 : Forces 13 101 12 [3,1,0,0,5,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159072 : Forces 13 101 11 [3,1,0,0,5,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243065⟩, step243066⟩, True.intro⟩, step243067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243069 : Forces 13 101 12 [3,1,0,0,5,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step243070 : Forces 13 101 12 [3,1,11,0,5,0,9,0,7,10,6,2] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step243071 : Forces 13 101 12 [3,1,0,11,5,0,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step243072 : Forces 13 101 12 [3,1,0,0,5,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243073 : Forces 13 101 12 [3,1,0,0,5,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159073 : Forces 13 101 11 [3,1,0,0,5,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243070⟩, step243071⟩, True.intro⟩, step243072⟩, True.intro⟩, step243073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94721 : Forces 13 101 10 [3,1,0,0,5,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159069⟩, step159070⟩, True.intro⟩, step159071⟩, True.intro⟩, step159072⟩, True.intro⟩, step159073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159074 : Forces 13 101 11 [3,1,0,0,5,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step338827 : Forces 13 101 13 [3,1,10,0,5,0,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step338828 : Forces 13 101 13 [3,1,10,12,5,0,0,9,7,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step338829 : Forces 13 101 13 [3,1,10,0,5,12,0,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step398353 : Forces 13 101 14 [3,1,10,0,5,0,12,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398354 : Forces 13 101 14 [3,1,10,13,5,0,12,9,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443550 : Forces 13 101 16 [3,1,10,0,5,13,12,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443551 : Forces 13 101 16 [3,1,10,15,5,13,12,9,7,0,6,2] [] Required := by
  refine collision 0 5 5 8 34 ?_
  decide +kernel

theorem step443552 : Forces 13 101 16 [3,1,10,0,5,13,12,9,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step429970 : Forces 13 101 15 [3,1,10,0,5,13,12,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step443550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398355 : Forces 13 101 14 [3,1,10,0,5,13,12,9,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429970
  decide +kernel

theorem step398356 : Forces 13 101 14 [3,1,10,0,5,0,12,9,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338830 : Forces 13 101 13 [3,1,10,0,5,0,12,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step398353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398354⟩, True.intro⟩, step398355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338831 : Forces 13 101 13 [3,1,10,0,5,0,0,9,7,12,6,2] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step243074 : Forces 13 101 12 [3,1,10,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338828⟩, True.intro⟩, step338829⟩, step338830⟩, True.intro⟩, True.intro⟩, step338831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159075 : Forces 13 101 11 [3,1,10,0,5,0,0,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step243074
  decide +kernel

theorem step243075 : Forces 13 101 12 [3,1,0,10,5,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step243076 : Forces 13 101 12 [3,1,11,10,5,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step243077 : Forces 13 101 12 [3,1,0,10,5,11,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step338832 : Forces 13 101 13 [3,1,0,10,5,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338833 : Forces 13 101 13 [3,1,12,10,5,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338834 : Forces 13 101 13 [3,1,0,10,5,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338835 : Forces 13 101 13 [3,1,0,10,5,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243078 : Forces 13 101 12 [3,1,0,10,5,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338833⟩, True.intro⟩, True.intro⟩, step338834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243079 : Forces 13 101 12 [3,1,0,10,5,0,0,9,7,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step159076 : Forces 13 101 11 [3,1,0,10,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243076⟩, True.intro⟩, True.intro⟩, step243077⟩, step243078⟩, True.intro⟩, True.intro⟩, step243079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243080 : Forces 13 101 12 [3,1,0,0,5,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243081 : Forces 13 101 12 [3,1,11,0,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step243082 : Forces 13 101 12 [3,1,0,11,5,10,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338836 : Forces 13 101 13 [3,1,0,0,5,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338837 : Forces 13 101 13 [3,1,12,0,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338838 : Forces 13 101 13 [3,1,0,12,5,10,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338839 : Forces 13 101 13 [3,1,0,0,5,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243083 : Forces 13 101 12 [3,1,0,0,5,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step338836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338837⟩, step338838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338840 : Forces 13 101 13 [3,1,0,0,5,10,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step338841 : Forces 13 101 13 [3,1,12,0,5,10,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338842 : Forces 13 101 13 [3,1,0,12,5,10,0,9,7,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338843 : Forces 13 101 13 [3,1,0,0,5,10,12,9,7,11,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step243084 : Forces 13 101 12 [3,1,0,0,5,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step338840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338841⟩, step338842⟩, True.intro⟩, True.intro⟩, step338843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159077 : Forces 13 101 11 [3,1,0,0,5,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243081⟩, step243082⟩, True.intro⟩, True.intro⟩, step243083⟩, True.intro⟩, True.intro⟩, step243084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243085 : Forces 13 101 12 [3,1,0,0,5,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398357 : Forces 13 101 14 [3,1,11,0,5,0,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429971 : Forces 13 101 15 [3,1,11,13,5,0,10,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429972 : Forces 13 101 15 [3,1,11,13,5,14,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step429973 : Forces 13 101 15 [3,1,11,13,5,0,10,9,7,14,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step398358 : Forces 13 101 14 [3,1,11,13,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step429971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429974 : Forces 13 101 15 [3,1,11,0,5,13,10,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429975 : Forces 13 101 15 [3,1,11,14,5,13,10,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step450459 : Forces 13 101 18 [3,1,11,0,5,13,10,9,7,14,6,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450460 : Forces 13 101 18 [3,1,11,17,5,13,10,9,7,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step448981 : Forces 13 101 17 [3,1,11,0,5,13,10,9,7,14,6,2] [] Required := by
  refine splitGap ?_ step450459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443553 : Forces 13 101 16 [3,1,11,0,5,13,10,9,7,14,6,2] [] Required := by
  refine advance 7 9 ?_ step448981
  decide +kernel

theorem step429976 : Forces 13 101 15 [3,1,11,0,5,13,10,9,7,14,6,2] [] Required := by
  refine advance 0 3 ?_ step443553
  decide +kernel

theorem step398359 : Forces 13 101 14 [3,1,11,0,5,13,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step429974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398360 : Forces 13 101 14 [3,1,11,0,5,0,10,9,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338844 : Forces 13 101 13 [3,1,11,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step398357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398358⟩, True.intro⟩, step398359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243086 : Forces 13 101 12 [3,1,11,0,5,0,10,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338844
  decide +kernel

theorem step243087 : Forces 13 101 12 [3,1,0,11,5,0,10,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step243088 : Forces 13 101 12 [3,1,0,0,5,11,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243089 : Forces 13 101 12 [3,1,0,0,5,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159078 : Forces 13 101 11 [3,1,0,0,5,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243086⟩, step243087⟩, True.intro⟩, step243088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159079 : Forces 13 101 11 [3,1,0,0,5,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94722 : Forces 13 101 10 [3,1,0,0,5,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step159074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159075⟩, step159076⟩, True.intro⟩, step159077⟩, step159078⟩, True.intro⟩, True.intro⟩, step159079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159080 : Forces 13 101 11 [3,1,0,0,5,0,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step159081 : Forces 13 101 11 [3,1,10,0,5,0,0,0,7,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x5513c631468a41852082902),(2381,p 0x4d13c63142908),(476,p 0x4cf3463142908)] ?_
  decide +kernel

theorem step159082 : Forces 13 101 11 [3,1,0,10,5,0,0,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step159083 : Forces 13 101 11 [3,1,0,0,5,10,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step243090 : Forces 13 101 12 [3,1,0,0,5,0,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step243091 : Forces 13 101 12 [3,1,11,0,5,0,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step243092 : Forces 13 101 12 [3,1,0,11,5,0,10,0,7,9,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step243093 : Forces 13 101 12 [3,1,0,0,5,11,10,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step243094 : Forces 13 101 12 [3,1,0,0,5,0,10,11,7,9,6,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step159084 : Forces 13 101 11 [3,1,0,0,5,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step243090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243091⟩, step243092⟩, True.intro⟩, step243093⟩, True.intro⟩, step243094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159085 : Forces 13 101 11 [3,1,0,0,5,0,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step94723 : Forces 13 101 10 [3,1,0,0,5,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step159080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159081⟩, step159082⟩, True.intro⟩, step159083⟩, step159084⟩, step159085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
