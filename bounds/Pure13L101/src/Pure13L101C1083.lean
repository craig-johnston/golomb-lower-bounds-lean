import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step74456 : Forces 13 101 10 [1,4,0,3,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step74457 : Forces 13 101 10 [1,4,9,3,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x64a5249a279a2948),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step134280 : Forces 13 101 11 [1,4,0,3,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step134281 : Forces 13 101 11 [1,4,10,3,9,0,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step210485 : Forces 13 101 12 [1,4,0,3,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210486 : Forces 13 101 12 [1,4,11,3,9,10,0,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step376881 : Forces 13 101 14 [1,4,0,3,9,10,11,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376882 : Forces 13 101 14 [1,4,13,3,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step418127 : Forces 13 101 15 [1,4,0,3,9,10,11,13,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418128 : Forces 13 101 15 [1,4,14,3,9,10,11,13,7,0,6,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step418129 : Forces 13 101 15 [1,4,0,3,9,10,11,13,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376883 : Forces 13 101 14 [1,4,0,3,9,10,11,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step418127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376884 : Forces 13 101 14 [1,4,0,3,9,10,11,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302979 : Forces 13 101 13 [1,4,0,3,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step376881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376883⟩, True.intro⟩, step376884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210487 : Forces 13 101 12 [1,4,0,3,9,10,11,0,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302979
  decide +kernel

theorem step376885 : Forces 13 101 14 [1,4,0,3,9,10,0,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376886 : Forces 13 101 14 [1,4,13,3,9,10,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418130 : Forces 13 101 15 [1,4,0,3,9,10,13,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418131 : Forces 13 101 15 [1,4,14,3,9,10,13,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418132 : Forces 13 101 15 [1,4,0,3,9,10,13,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376887 : Forces 13 101 14 [1,4,0,3,9,10,13,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step418130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376888 : Forces 13 101 14 [1,4,0,3,9,10,0,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302980 : Forces 13 101 13 [1,4,0,3,9,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step376885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376887⟩, True.intro⟩, True.intro⟩, step376888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210488 : Forces 13 101 12 [1,4,0,3,9,10,0,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302980
  decide +kernel

theorem step210489 : Forces 13 101 12 [1,4,0,3,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134282 : Forces 13 101 11 [1,4,0,3,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210487⟩, step210488⟩, True.intro⟩, step210489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210490 : Forces 13 101 12 [1,4,0,3,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210491 : Forces 13 101 12 [1,4,11,3,9,0,10,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376889 : Forces 13 101 14 [1,4,0,3,9,11,10,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376890 : Forces 13 101 14 [1,4,13,3,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step376891 : Forces 13 101 14 [1,4,0,3,9,11,10,13,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step376892 : Forces 13 101 14 [1,4,0,3,9,11,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302981 : Forces 13 101 13 [1,4,0,3,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step376889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376891⟩, True.intro⟩, step376892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210492 : Forces 13 101 12 [1,4,0,3,9,11,10,0,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302981
  decide +kernel

theorem step376893 : Forces 13 101 14 [1,4,0,3,9,0,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376894 : Forces 13 101 14 [1,4,13,3,9,0,10,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418133 : Forces 13 101 15 [1,4,0,3,9,13,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418134 : Forces 13 101 15 [1,4,14,3,9,13,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418135 : Forces 13 101 15 [1,4,0,3,9,13,10,11,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376895 : Forces 13 101 14 [1,4,0,3,9,13,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step418133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376896 : Forces 13 101 14 [1,4,0,3,9,0,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step302982 : Forces 13 101 13 [1,4,0,3,9,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step376893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376894⟩, True.intro⟩, True.intro⟩, step376895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210493 : Forces 13 101 12 [1,4,0,3,9,0,10,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302982
  decide +kernel

theorem step376897 : Forces 13 101 14 [1,4,0,3,9,0,10,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376898 : Forces 13 101 14 [1,4,13,3,9,0,10,0,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step418136 : Forces 13 101 15 [1,4,0,3,9,13,10,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418137 : Forces 13 101 15 [1,4,14,3,9,13,10,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418138 : Forces 13 101 15 [1,4,0,3,9,13,10,14,7,11,6,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step376899 : Forces 13 101 14 [1,4,0,3,9,13,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step418136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418139 : Forces 13 101 15 [1,4,0,3,9,0,10,13,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418140 : Forces 13 101 15 [1,4,14,3,9,0,10,13,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418141 : Forces 13 101 15 [1,4,0,3,9,14,10,13,7,11,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step376900 : Forces 13 101 14 [1,4,0,3,9,0,10,13,7,11,6,2] [] Required := by
  refine splitGap ?_ step418139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418140⟩, True.intro⟩, True.intro⟩, step418141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302983 : Forces 13 101 13 [1,4,0,3,9,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step376897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376898⟩, True.intro⟩, True.intro⟩, step376899⟩, True.intro⟩, step376900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210494 : Forces 13 101 12 [1,4,0,3,9,0,10,0,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step302983
  decide +kernel

theorem step134283 : Forces 13 101 11 [1,4,0,3,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210491⟩, True.intro⟩, True.intro⟩, step210492⟩, True.intro⟩, step210493⟩, True.intro⟩, step210494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210495 : Forces 13 101 12 [1,4,0,3,9,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210496 : Forces 13 101 12 [1,4,11,3,9,0,0,10,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step376901 : Forces 13 101 14 [1,4,0,3,9,11,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376902 : Forces 13 101 14 [1,4,13,3,9,11,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376903 : Forces 13 101 14 [1,4,0,3,9,11,13,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step376904 : Forces 13 101 14 [1,4,0,3,9,11,0,10,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step302984 : Forces 13 101 13 [1,4,0,3,9,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step376901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376903⟩, True.intro⟩, True.intro⟩, step376904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210497 : Forces 13 101 12 [1,4,0,3,9,11,0,10,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302984
  decide +kernel

theorem step376905 : Forces 13 101 14 [1,4,0,3,9,0,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376906 : Forces 13 101 14 [1,4,13,3,9,0,11,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step418142 : Forces 13 101 15 [1,4,0,3,9,13,11,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418143 : Forces 13 101 15 [1,4,14,3,9,13,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step418144 : Forces 13 101 15 [1,4,0,3,9,13,11,10,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376907 : Forces 13 101 14 [1,4,0,3,9,13,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step418142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376908 : Forces 13 101 14 [1,4,0,3,9,0,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step302985 : Forces 13 101 13 [1,4,0,3,9,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step376905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376906⟩, True.intro⟩, True.intro⟩, step376907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210498 : Forces 13 101 12 [1,4,0,3,9,0,11,10,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302985
  decide +kernel

theorem step210499 : Forces 13 101 12 [1,4,0,3,9,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134284 : Forces 13 101 11 [1,4,0,3,9,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step210495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210496⟩, True.intro⟩, True.intro⟩, step210497⟩, step210498⟩, True.intro⟩, True.intro⟩, step210499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134285 : Forces 13 101 11 [1,4,0,3,9,0,0,0,7,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step74458 : Forces 13 101 10 [1,4,0,3,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134281⟩, True.intro⟩, True.intro⟩, step134282⟩, step134283⟩, step134284⟩, True.intro⟩, step134285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134286 : Forces 13 101 11 [1,4,0,3,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134287 : Forces 13 101 11 [1,4,10,3,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step210500 : Forces 13 101 12 [1,4,0,3,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210501 : Forces 13 101 12 [1,4,11,3,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step302986 : Forces 13 101 13 [1,4,0,3,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302987 : Forces 13 101 13 [1,4,12,3,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step302988 : Forces 13 101 13 [1,4,0,3,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step302989 : Forces 13 101 13 [1,4,0,3,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210502 : Forces 13 101 12 [1,4,0,3,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step302986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302988⟩, True.intro⟩, step302989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302990 : Forces 13 101 13 [1,4,0,3,10,9,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302991 : Forces 13 101 13 [1,4,12,3,10,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step418145 : Forces 13 101 15 [1,4,0,3,10,9,12,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418146 : Forces 13 101 15 [1,4,14,3,10,9,12,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418147 : Forces 13 101 15 [1,4,0,3,10,9,12,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376909 : Forces 13 101 14 [1,4,0,3,10,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step418145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302992 : Forces 13 101 13 [1,4,0,3,10,9,12,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376909
  decide +kernel

theorem step302993 : Forces 13 101 13 [1,4,0,3,10,9,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210503 : Forces 13 101 12 [1,4,0,3,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step302990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302992⟩, True.intro⟩, True.intro⟩, step302993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210504 : Forces 13 101 12 [1,4,0,3,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134288 : Forces 13 101 11 [1,4,0,3,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210502⟩, step210503⟩, True.intro⟩, step210504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210505 : Forces 13 101 12 [1,4,0,3,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210506 : Forces 13 101 12 [1,4,11,3,0,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step302994 : Forces 13 101 13 [1,4,0,3,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302995 : Forces 13 101 13 [1,4,12,3,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step302996 : Forces 13 101 13 [1,4,0,3,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step302997 : Forces 13 101 13 [1,4,0,3,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210507 : Forces 13 101 12 [1,4,0,3,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step302994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302996⟩, True.intro⟩, step302997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302998 : Forces 13 101 13 [1,4,0,3,0,9,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302999 : Forces 13 101 13 [1,4,12,3,0,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step303000 : Forces 13 101 13 [1,4,0,3,12,9,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step303001 : Forces 13 101 13 [1,4,0,3,0,9,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210508 : Forces 13 101 12 [1,4,0,3,0,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step302998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302999⟩, True.intro⟩, step303000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210509 : Forces 13 101 12 [1,4,0,3,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step134289 : Forces 13 101 11 [1,4,0,3,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210506⟩, True.intro⟩, step210507⟩, True.intro⟩, True.intro⟩, step210508⟩, True.intro⟩, step210509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210510 : Forces 13 101 12 [1,4,0,3,0,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210511 : Forces 13 101 12 [1,4,11,3,0,9,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc94a4911ce61a3148),(1,p 0xc94a4911ce61a2948),(1,p 0x14a5111ce6162948)] ?_
  decide +kernel

theorem step303002 : Forces 13 101 13 [1,4,0,3,11,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303003 : Forces 13 101 13 [1,4,12,3,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step376910 : Forces 13 101 14 [1,4,0,3,11,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376911 : Forces 13 101 14 [1,4,13,3,11,9,12,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376912 : Forces 13 101 14 [1,4,0,3,11,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step303004 : Forces 13 101 13 [1,4,0,3,11,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step376910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303005 : Forces 13 101 13 [1,4,0,3,11,9,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210512 : Forces 13 101 12 [1,4,0,3,11,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step303002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303004⟩, True.intro⟩, True.intro⟩, step303005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303006 : Forces 13 101 13 [1,4,0,3,0,9,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303007 : Forces 13 101 13 [1,4,12,3,0,9,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step303008 : Forces 13 101 13 [1,4,0,3,12,9,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step303009 : Forces 13 101 13 [1,4,0,3,0,9,11,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210513 : Forces 13 101 12 [1,4,0,3,0,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step303006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303007⟩, True.intro⟩, step303008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210514 : Forces 13 101 12 [1,4,0,3,0,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134290 : Forces 13 101 11 [1,4,0,3,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step210510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210511⟩, True.intro⟩, step210512⟩, True.intro⟩, step210513⟩, True.intro⟩, True.intro⟩, step210514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210515 : Forces 13 101 12 [1,4,0,3,0,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210516 : Forces 13 101 12 [1,4,11,3,0,9,0,0,7,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step210517 : Forces 13 101 12 [1,4,0,3,11,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step303010 : Forces 13 101 13 [1,4,0,3,0,9,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303011 : Forces 13 101 13 [1,4,12,3,0,9,11,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step376913 : Forces 13 101 14 [1,4,0,3,12,9,11,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step376914 : Forces 13 101 14 [1,4,13,3,12,9,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376915 : Forces 13 101 14 [1,4,0,3,12,9,11,13,7,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step303012 : Forces 13 101 13 [1,4,0,3,12,9,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step376913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303013 : Forces 13 101 13 [1,4,0,3,0,9,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210518 : Forces 13 101 12 [1,4,0,3,0,9,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step303010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303011⟩, True.intro⟩, step303012⟩, True.intro⟩, True.intro⟩, step303013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210519 : Forces 13 101 12 [1,4,0,3,0,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step134291 : Forces 13 101 11 [1,4,0,3,0,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step210515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210516⟩, True.intro⟩, step210517⟩, True.intro⟩, step210518⟩, step210519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74459 : Forces 13 101 10 [1,4,0,3,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134287⟩, True.intro⟩, step134288⟩, True.intro⟩, step134289⟩, step134290⟩, True.intro⟩, step134291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134292 : Forces 13 101 11 [1,4,0,3,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134293 : Forces 13 101 11 [1,4,10,3,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step210520 : Forces 13 101 12 [1,4,0,3,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210521 : Forces 13 101 12 [1,4,11,3,10,0,9,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step303014 : Forces 13 101 13 [1,4,0,3,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303015 : Forces 13 101 13 [1,4,12,3,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step303016 : Forces 13 101 13 [1,4,0,3,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step303017 : Forces 13 101 13 [1,4,0,3,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210522 : Forces 13 101 12 [1,4,0,3,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step303014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303016⟩, True.intro⟩, step303017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303018 : Forces 13 101 13 [1,4,0,3,10,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step303019 : Forces 13 101 13 [1,4,12,3,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step418148 : Forces 13 101 15 [1,4,0,3,10,12,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418149 : Forces 13 101 15 [1,4,14,3,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418150 : Forces 13 101 15 [1,4,0,3,10,12,9,11,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376916 : Forces 13 101 14 [1,4,0,3,10,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step418148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303020 : Forces 13 101 13 [1,4,0,3,10,12,9,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376916
  decide +kernel

theorem step303021 : Forces 13 101 13 [1,4,0,3,10,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210523 : Forces 13 101 12 [1,4,0,3,10,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step303018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303019⟩, True.intro⟩, True.intro⟩, step303020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303022 : Forces 13 101 13 [1,4,0,3,10,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303023 : Forces 13 101 13 [1,4,12,3,10,0,9,0,7,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step418151 : Forces 13 101 15 [1,4,0,3,10,12,9,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step418152 : Forces 13 101 15 [1,4,14,3,10,12,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418153 : Forces 13 101 15 [1,4,0,3,10,12,9,14,7,11,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step376917 : Forces 13 101 14 [1,4,0,3,10,12,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step418151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303024 : Forces 13 101 13 [1,4,0,3,10,12,9,0,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step376917
  decide +kernel

theorem step303025 : Forces 13 101 13 [1,4,0,3,10,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step210524 : Forces 13 101 12 [1,4,0,3,10,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step303022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303023⟩, True.intro⟩, True.intro⟩, step303024⟩, True.intro⟩, step303025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134294 : Forces 13 101 11 [1,4,0,3,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210521⟩, True.intro⟩, True.intro⟩, step210522⟩, True.intro⟩, step210523⟩, True.intro⟩, step210524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210525 : Forces 13 101 12 [1,4,0,3,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210526 : Forces 13 101 12 [1,4,11,3,0,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step303026 : Forces 13 101 13 [1,4,0,3,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303027 : Forces 13 101 13 [1,4,12,3,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step303028 : Forces 13 101 13 [1,4,0,3,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step303029 : Forces 13 101 13 [1,4,0,3,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step210527 : Forces 13 101 12 [1,4,0,3,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step303026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303028⟩, True.intro⟩, step303029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303030 : Forces 13 101 13 [1,4,0,3,0,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303031 : Forces 13 101 13 [1,4,12,3,0,10,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step376918 : Forces 13 101 14 [1,4,0,3,12,10,9,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376919 : Forces 13 101 14 [1,4,13,3,12,10,9,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376920 : Forces 13 101 14 [1,4,0,3,12,10,9,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step303032 : Forces 13 101 13 [1,4,0,3,12,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step376918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303033 : Forces 13 101 13 [1,4,0,3,0,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210528 : Forces 13 101 12 [1,4,0,3,0,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step303030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303031⟩, True.intro⟩, step303032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210529 : Forces 13 101 12 [1,4,0,3,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step134295 : Forces 13 101 11 [1,4,0,3,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step210525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210526⟩, True.intro⟩, step210527⟩, True.intro⟩, True.intro⟩, step210528⟩, True.intro⟩, step210529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210530 : Forces 13 101 12 [1,4,0,3,0,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210531 : Forces 13 101 12 [1,4,11,3,0,0,9,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step303034 : Forces 13 101 13 [1,4,0,3,11,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step303035 : Forces 13 101 13 [1,4,12,3,11,0,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step303036 : Forces 13 101 13 [1,4,0,3,11,12,9,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step303037 : Forces 13 101 13 [1,4,0,3,11,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210532 : Forces 13 101 12 [1,4,0,3,11,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step303034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303035⟩, True.intro⟩, True.intro⟩, step303036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303038 : Forces 13 101 13 [1,4,0,3,0,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303039 : Forces 13 101 13 [1,4,12,3,0,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step303040 : Forces 13 101 13 [1,4,0,3,12,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step303041 : Forces 13 101 13 [1,4,0,3,0,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210533 : Forces 13 101 12 [1,4,0,3,0,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step303038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303039⟩, True.intro⟩, step303040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210534 : Forces 13 101 12 [1,4,0,3,0,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step134296 : Forces 13 101 11 [1,4,0,3,0,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step210530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210531⟩, True.intro⟩, step210532⟩, step210533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210535 : Forces 13 101 12 [1,4,0,3,0,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210536 : Forces 13 101 12 [1,4,11,3,0,0,9,0,7,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step303042 : Forces 13 101 13 [1,4,0,3,11,0,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303043 : Forces 13 101 13 [1,4,12,3,11,0,9,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step303044 : Forces 13 101 13 [1,4,0,3,11,12,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step376921 : Forces 13 101 14 [1,4,0,3,11,0,9,12,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376922 : Forces 13 101 14 [1,4,13,3,11,0,9,12,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step438462 : Forces 13 101 16 [1,4,0,3,11,13,9,12,7,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step438463 : Forces 13 101 16 [1,4,15,3,11,13,9,12,7,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step418154 : Forces 13 101 15 [1,4,0,3,11,13,9,12,7,10,6,2] [] Required := by
  refine splitGap ?_ step438462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376923 : Forces 13 101 14 [1,4,0,3,11,13,9,12,7,10,6,2] [] Required := by
  refine advance 3 5 ?_ step418154
  decide +kernel

theorem step303045 : Forces 13 101 13 [1,4,0,3,11,0,9,12,7,10,6,2] [] Required := by
  refine splitGap ?_ step376921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376922⟩, True.intro⟩, True.intro⟩, step376923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210537 : Forces 13 101 12 [1,4,0,3,11,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step303042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303043⟩, True.intro⟩, True.intro⟩, step303044⟩, True.intro⟩, step303045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303046 : Forces 13 101 13 [1,4,0,3,0,11,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303047 : Forces 13 101 13 [1,4,12,3,0,11,9,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step303048 : Forces 13 101 13 [1,4,0,3,12,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step376924 : Forces 13 101 14 [1,4,0,3,0,11,9,12,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376925 : Forces 13 101 14 [1,4,13,3,0,11,9,12,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376926 : Forces 13 101 14 [1,4,0,3,13,11,9,12,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step303049 : Forces 13 101 13 [1,4,0,3,0,11,9,12,7,10,6,2] [] Required := by
  refine splitGap ?_ step376924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376925⟩, True.intro⟩, step376926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210538 : Forces 13 101 12 [1,4,0,3,0,11,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step303046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303047⟩, True.intro⟩, step303048⟩, True.intro⟩, True.intro⟩, step303049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210539 : Forces 13 101 12 [1,4,0,3,0,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step134297 : Forces 13 101 11 [1,4,0,3,0,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step210535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210536⟩, True.intro⟩, step210537⟩, step210538⟩, True.intro⟩, step210539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74460 : Forces 13 101 10 [1,4,0,3,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step134292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134293⟩, True.intro⟩, step134294⟩, step134295⟩, True.intro⟩, step134296⟩, True.intro⟩, step134297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134298 : Forces 13 101 11 [1,4,0,3,0,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134299 : Forces 13 101 11 [1,4,10,3,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step210540 : Forces 13 101 12 [1,4,0,3,10,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210541 : Forces 13 101 12 [1,4,11,3,10,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step303050 : Forces 13 101 13 [1,4,0,3,10,11,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303051 : Forces 13 101 13 [1,4,12,3,10,11,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step303052 : Forces 13 101 13 [1,4,0,3,10,11,12,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step418155 : Forces 13 101 15 [1,4,0,3,10,11,0,9,7,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418156 : Forces 13 101 15 [1,4,14,3,10,11,0,9,7,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step418157 : Forces 13 101 15 [1,4,0,3,10,11,14,9,7,12,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step376927 : Forces 13 101 14 [1,4,0,3,10,11,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step418155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303053 : Forces 13 101 13 [1,4,0,3,10,11,0,9,7,12,6,2] [] Required := by
  refine advance 3 5 ?_ step376927
  decide +kernel

theorem step210542 : Forces 13 101 12 [1,4,0,3,10,11,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303052⟩, True.intro⟩, True.intro⟩, step303053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303054 : Forces 13 101 13 [1,4,0,3,10,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step303055 : Forces 13 101 13 [1,4,12,3,10,0,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step418158 : Forces 13 101 15 [1,4,0,3,10,12,11,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418159 : Forces 13 101 15 [1,4,14,3,10,12,11,9,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418160 : Forces 13 101 15 [1,4,0,3,10,12,11,9,7,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376928 : Forces 13 101 14 [1,4,0,3,10,12,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step418158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303056 : Forces 13 101 13 [1,4,0,3,10,12,11,9,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376928
  decide +kernel

theorem step303057 : Forces 13 101 13 [1,4,0,3,10,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210543 : Forces 13 101 12 [1,4,0,3,10,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303055⟩, True.intro⟩, True.intro⟩, step303056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303058 : Forces 13 101 13 [1,4,0,3,10,0,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step303059 : Forces 13 101 13 [1,4,12,3,10,0,0,9,7,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step418161 : Forces 13 101 15 [1,4,0,3,10,12,0,9,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418162 : Forces 13 101 15 [1,4,14,3,10,12,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418163 : Forces 13 101 15 [1,4,0,3,10,12,14,9,7,11,6,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step376929 : Forces 13 101 14 [1,4,0,3,10,12,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step418161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303060 : Forces 13 101 13 [1,4,0,3,10,12,0,9,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step376929
  decide +kernel

theorem step303061 : Forces 13 101 13 [1,4,0,3,10,0,12,9,7,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step210544 : Forces 13 101 12 [1,4,0,3,10,0,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step303058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303059⟩, True.intro⟩, True.intro⟩, step303060⟩, step303061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134300 : Forces 13 101 11 [1,4,0,3,10,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step210540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210541⟩, True.intro⟩, True.intro⟩, step210542⟩, step210543⟩, True.intro⟩, True.intro⟩, step210544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210545 : Forces 13 101 12 [1,4,0,3,0,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210546 : Forces 13 101 12 [1,4,11,3,0,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step303062 : Forces 13 101 13 [1,4,0,3,11,10,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step303063 : Forces 13 101 13 [1,4,12,3,11,10,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step303064 : Forces 13 101 13 [1,4,0,3,11,10,12,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step376930 : Forces 13 101 14 [1,4,0,3,11,10,0,9,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376931 : Forces 13 101 14 [1,4,13,3,11,10,0,9,7,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376932 : Forces 13 101 14 [1,4,0,3,11,10,13,9,7,12,6,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step303065 : Forces 13 101 13 [1,4,0,3,11,10,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step376930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210547 : Forces 13 101 12 [1,4,0,3,11,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303064⟩, True.intro⟩, True.intro⟩, step303065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303066 : Forces 13 101 13 [1,4,0,3,0,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303067 : Forces 13 101 13 [1,4,12,3,0,10,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376933 : Forces 13 101 14 [1,4,0,3,12,10,11,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376934 : Forces 13 101 14 [1,4,13,3,12,10,11,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376935 : Forces 13 101 14 [1,4,0,3,12,10,11,9,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step303068 : Forces 13 101 13 [1,4,0,3,12,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step376933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303069 : Forces 13 101 13 [1,4,0,3,0,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210548 : Forces 13 101 12 [1,4,0,3,0,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303067⟩, True.intro⟩, step303068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303070 : Forces 13 101 13 [1,4,0,3,0,10,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303071 : Forces 13 101 13 [1,4,12,3,0,10,0,9,7,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step376936 : Forces 13 101 14 [1,4,0,3,12,10,0,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376937 : Forces 13 101 14 [1,4,13,3,12,10,0,9,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376938 : Forces 13 101 14 [1,4,0,3,12,10,13,9,7,11,6,2] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step303072 : Forces 13 101 13 [1,4,0,3,12,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step376936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376939 : Forces 13 101 14 [1,4,0,3,0,10,12,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376940 : Forces 13 101 14 [1,4,13,3,0,10,12,9,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376941 : Forces 13 101 14 [1,4,0,3,13,10,12,9,7,11,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step303073 : Forces 13 101 13 [1,4,0,3,0,10,12,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step376939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376940⟩, True.intro⟩, step376941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210549 : Forces 13 101 12 [1,4,0,3,0,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step303070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303071⟩, True.intro⟩, step303072⟩, True.intro⟩, step303073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134301 : Forces 13 101 11 [1,4,0,3,0,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step210545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210546⟩, True.intro⟩, step210547⟩, True.intro⟩, step210548⟩, True.intro⟩, True.intro⟩, step210549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210550 : Forces 13 101 12 [1,4,0,3,0,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210551 : Forces 13 101 12 [1,4,11,3,0,0,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step303074 : Forces 13 101 13 [1,4,0,3,11,0,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step303075 : Forces 13 101 13 [1,4,12,3,11,0,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step303076 : Forces 13 101 13 [1,4,0,3,11,12,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step303077 : Forces 13 101 13 [1,4,0,3,11,0,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210552 : Forces 13 101 12 [1,4,0,3,11,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303075⟩, True.intro⟩, True.intro⟩, step303076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303078 : Forces 13 101 13 [1,4,0,3,0,11,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303079 : Forces 13 101 13 [1,4,12,3,0,11,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step303080 : Forces 13 101 13 [1,4,0,3,12,11,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step303081 : Forces 13 101 13 [1,4,0,3,0,11,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step210553 : Forces 13 101 12 [1,4,0,3,0,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step303078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303079⟩, True.intro⟩, step303080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210554 : Forces 13 101 12 [1,4,0,3,0,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step134302 : Forces 13 101 11 [1,4,0,3,0,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step210550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210551⟩, True.intro⟩, step210552⟩, step210553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134303 : Forces 13 101 11 [1,4,0,3,0,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step74461 : Forces 13 101 10 [1,4,0,3,0,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step134298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134299⟩, True.intro⟩, step134300⟩, step134301⟩, step134302⟩, True.intro⟩, True.intro⟩, step134303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134304 : Forces 13 101 11 [1,4,0,3,0,0,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step134305 : Forces 13 101 11 [1,4,10,3,0,0,0,0,7,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step210555 : Forces 13 101 12 [1,4,0,3,10,0,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step210556 : Forces 13 101 12 [1,4,11,3,10,0,0,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step210557 : Forces 13 101 12 [1,4,0,3,10,11,0,0,7,9,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step303082 : Forces 13 101 13 [1,4,0,3,10,0,11,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303083 : Forces 13 101 13 [1,4,12,3,10,0,11,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303084 : Forces 13 101 13 [1,4,0,3,10,12,11,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step303085 : Forces 13 101 13 [1,4,0,3,10,0,11,12,7,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step210558 : Forces 13 101 12 [1,4,0,3,10,0,11,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step303082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303083⟩, True.intro⟩, True.intro⟩, step303084⟩, True.intro⟩, step303085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210559 : Forces 13 101 12 [1,4,0,3,10,0,0,11,7,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step134306 : Forces 13 101 11 [1,4,0,3,10,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step210555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210556⟩, True.intro⟩, True.intro⟩, step210557⟩, step210558⟩, step210559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210560 : Forces 13 101 12 [1,4,0,3,0,10,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210561 : Forces 13 101 12 [1,4,11,3,0,10,0,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step210562 : Forces 13 101 12 [1,4,0,3,11,10,0,0,7,9,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step303086 : Forces 13 101 13 [1,4,0,3,0,10,11,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303087 : Forces 13 101 13 [1,4,12,3,0,10,11,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303088 : Forces 13 101 13 [1,4,0,3,12,10,11,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376942 : Forces 13 101 14 [1,4,0,3,0,10,11,12,7,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376943 : Forces 13 101 14 [1,4,13,3,0,10,11,12,7,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376944 : Forces 13 101 14 [1,4,0,3,13,10,11,12,7,9,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step303089 : Forces 13 101 13 [1,4,0,3,0,10,11,12,7,9,6,2] [] Required := by
  refine splitGap ?_ step376942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376943⟩, True.intro⟩, step376944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210563 : Forces 13 101 12 [1,4,0,3,0,10,11,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step303086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303087⟩, True.intro⟩, step303088⟩, True.intro⟩, True.intro⟩, step303089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303090 : Forces 13 101 13 [1,4,0,3,0,10,0,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303091 : Forces 13 101 13 [1,4,12,3,0,10,0,11,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303092 : Forces 13 101 13 [1,4,0,3,12,10,0,11,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303093 : Forces 13 101 13 [1,4,0,3,0,10,12,11,7,9,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step210564 : Forces 13 101 12 [1,4,0,3,0,10,0,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step303090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303091⟩, True.intro⟩, step303092⟩, True.intro⟩, step303093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134307 : Forces 13 101 11 [1,4,0,3,0,10,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step210560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210561⟩, True.intro⟩, step210562⟩, True.intro⟩, step210563⟩, step210564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210565 : Forces 13 101 12 [1,4,0,3,0,0,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210566 : Forces 13 101 12 [1,4,11,3,0,0,10,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step303094 : Forces 13 101 13 [1,4,0,3,11,0,10,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303095 : Forces 13 101 13 [1,4,12,3,11,0,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303096 : Forces 13 101 13 [1,4,0,3,11,12,10,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step303097 : Forces 13 101 13 [1,4,0,3,11,0,10,12,7,9,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step210567 : Forces 13 101 12 [1,4,0,3,11,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step303094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303095⟩, True.intro⟩, True.intro⟩, step303096⟩, True.intro⟩, step303097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303098 : Forces 13 101 13 [1,4,0,3,0,11,10,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step303099 : Forces 13 101 13 [1,4,12,3,0,11,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303100 : Forces 13 101 13 [1,4,0,3,12,11,10,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303101 : Forces 13 101 13 [1,4,0,3,0,11,10,12,7,9,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step210568 : Forces 13 101 12 [1,4,0,3,0,11,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step303098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303099⟩, True.intro⟩, step303100⟩, True.intro⟩, True.intro⟩, step303101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210569 : Forces 13 101 12 [1,4,0,3,0,0,10,11,7,9,6,2] [] Required := by
  refine priced 7 [(1,p 0x89e39482c418820c2)] ?_
  decide +kernel

theorem step134308 : Forces 13 101 11 [1,4,0,3,0,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step210565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210566⟩, True.intro⟩, step210567⟩, step210568⟩, True.intro⟩, step210569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134309 : Forces 13 101 11 [1,4,0,3,0,0,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step74462 : Forces 13 101 10 [1,4,0,3,0,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step134304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134305⟩, True.intro⟩, step134306⟩, step134307⟩, step134308⟩, step134309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34882 : Forces 13 101 9 [1,4,0,3,0,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step74456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74457⟩, True.intro⟩, step74458⟩, step74459⟩, step74460⟩, step74461⟩, True.intro⟩, step74462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15514 : Forces 13 101 8 [1,4,0,3,0,0,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34882
  decide +kernel

end Pure13L101
