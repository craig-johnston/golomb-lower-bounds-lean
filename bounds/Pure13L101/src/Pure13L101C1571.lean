import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87393 : Forces 13 101 10 [1,7,0,4,0,0,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step87394 : Forces 13 101 10 [1,7,9,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x3262924d344f18a40a51852882942),(1111,p 0xc98a4934cf3462902946),(2222,p 0x89e318c)] ?_
  decide +kernel

theorem step149233 : Forces 13 101 11 [1,7,0,4,9,0,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step149234 : Forces 13 101 11 [1,7,10,4,9,0,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step227510 : Forces 13 101 12 [1,7,0,4,9,10,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227511 : Forces 13 101 12 [1,7,11,4,9,10,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320798 : Forces 13 101 13 [1,7,0,4,9,10,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320799 : Forces 13 101 13 [1,7,12,4,9,10,11,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320800 : Forces 13 101 13 [1,7,0,4,9,10,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step320801 : Forces 13 101 13 [1,7,0,4,9,10,11,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step227512 : Forces 13 101 12 [1,7,0,4,9,10,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320800⟩, True.intro⟩, step320801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320802 : Forces 13 101 13 [1,7,0,4,9,10,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320803 : Forces 13 101 13 [1,7,12,4,9,10,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320804 : Forces 13 101 13 [1,7,0,4,9,10,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step320805 : Forces 13 101 13 [1,7,0,4,9,10,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227513 : Forces 13 101 12 [1,7,0,4,9,10,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320804⟩, True.intro⟩, True.intro⟩, step320805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227514 : Forces 13 101 12 [1,7,0,4,9,10,0,0,6,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step149235 : Forces 13 101 11 [1,7,0,4,9,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227512⟩, step227513⟩, True.intro⟩, step227514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227515 : Forces 13 101 12 [1,7,0,4,9,0,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227516 : Forces 13 101 12 [1,7,11,4,9,0,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step320806 : Forces 13 101 13 [1,7,0,4,9,11,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320807 : Forces 13 101 13 [1,7,12,4,9,11,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step425265 : Forces 13 101 15 [1,7,0,4,9,11,10,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425266 : Forces 13 101 15 [1,7,14,4,9,11,10,12,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step425267 : Forces 13 101 15 [1,7,0,4,9,11,10,12,6,14,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step388791 : Forces 13 101 14 [1,7,0,4,9,11,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320808 : Forces 13 101 13 [1,7,0,4,9,11,10,12,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388791
  decide +kernel

theorem step320809 : Forces 13 101 13 [1,7,0,4,9,11,10,0,6,12,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step227517 : Forces 13 101 12 [1,7,0,4,9,11,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320808⟩, True.intro⟩, step320809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320810 : Forces 13 101 13 [1,7,0,4,9,0,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320811 : Forces 13 101 13 [1,7,12,4,9,0,10,11,6,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143988)] ?_
  decide +kernel

theorem step320812 : Forces 13 101 13 [1,7,0,4,9,12,10,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320813 : Forces 13 101 13 [1,7,0,4,9,0,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227518 : Forces 13 101 12 [1,7,0,4,9,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320811⟩, True.intro⟩, True.intro⟩, step320812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320814 : Forces 13 101 13 [1,7,0,4,9,0,10,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320815 : Forces 13 101 13 [1,7,12,4,9,0,10,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320816 : Forces 13 101 13 [1,7,0,4,9,12,10,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step320817 : Forces 13 101 13 [1,7,0,4,9,0,10,12,6,11,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step227519 : Forces 13 101 12 [1,7,0,4,9,0,10,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step320814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320815⟩, True.intro⟩, True.intro⟩, step320816⟩, True.intro⟩, step320817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149236 : Forces 13 101 11 [1,7,0,4,9,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227516⟩, True.intro⟩, True.intro⟩, step227517⟩, True.intro⟩, step227518⟩, True.intro⟩, step227519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227520 : Forces 13 101 12 [1,7,0,4,9,0,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227521 : Forces 13 101 12 [1,7,11,4,9,0,0,10,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step320818 : Forces 13 101 13 [1,7,0,4,9,11,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320819 : Forces 13 101 13 [1,7,12,4,9,11,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step425268 : Forces 13 101 15 [1,7,0,4,9,11,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425269 : Forces 13 101 15 [1,7,14,4,9,11,12,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425270 : Forces 13 101 15 [1,7,0,4,9,11,12,10,6,14,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step388792 : Forces 13 101 14 [1,7,0,4,9,11,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320820 : Forces 13 101 13 [1,7,0,4,9,11,12,10,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388792
  decide +kernel

theorem step320821 : Forces 13 101 13 [1,7,0,4,9,11,0,10,6,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x4c839839ca2c418820c2)] ?_
  decide +kernel

theorem step227522 : Forces 13 101 12 [1,7,0,4,9,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320820⟩, True.intro⟩, True.intro⟩, step320821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320822 : Forces 13 101 13 [1,7,0,4,9,0,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320823 : Forces 13 101 13 [1,7,12,4,9,0,11,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320824 : Forces 13 101 13 [1,7,0,4,9,12,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320825 : Forces 13 101 13 [1,7,0,4,9,0,11,10,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step227523 : Forces 13 101 12 [1,7,0,4,9,0,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320823⟩, True.intro⟩, True.intro⟩, step320824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227524 : Forces 13 101 12 [1,7,0,4,9,0,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149237 : Forces 13 101 11 [1,7,0,4,9,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step227520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227521⟩, True.intro⟩, True.intro⟩, step227522⟩, step227523⟩, True.intro⟩, True.intro⟩, step227524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149238 : Forces 13 101 11 [1,7,0,4,9,0,0,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87395 : Forces 13 101 10 [1,7,0,4,9,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149234⟩, True.intro⟩, True.intro⟩, step149235⟩, step149236⟩, step149237⟩, True.intro⟩, step149238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149239 : Forces 13 101 11 [1,7,0,4,0,9,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227525 : Forces 13 101 12 [1,7,10,4,0,9,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step227526 : Forces 13 101 12 [1,7,10,4,11,9,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step320826 : Forces 13 101 13 [1,7,10,4,0,9,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320827 : Forces 13 101 13 [1,7,10,4,12,9,11,0,6,0,3,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step320828 : Forces 13 101 13 [1,7,10,4,0,9,11,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step320829 : Forces 13 101 13 [1,7,10,4,0,9,11,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227527 : Forces 13 101 12 [1,7,10,4,0,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320827⟩, True.intro⟩, True.intro⟩, step320828⟩, True.intro⟩, step320829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227528 : Forces 13 101 12 [1,7,10,4,0,9,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step227529 : Forces 13 101 12 [1,7,10,4,0,9,0,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149240 : Forces 13 101 11 [1,7,10,4,0,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227526⟩, True.intro⟩, step227527⟩, step227528⟩, True.intro⟩, step227529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227530 : Forces 13 101 12 [1,7,0,4,10,9,0,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step227531 : Forces 13 101 12 [1,7,11,4,10,9,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320830 : Forces 13 101 13 [1,7,0,4,10,9,11,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320831 : Forces 13 101 13 [1,7,12,4,10,9,11,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step320832 : Forces 13 101 13 [1,7,0,4,10,9,11,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step320833 : Forces 13 101 13 [1,7,0,4,10,9,11,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 12 23 ?_
  decide +kernel

theorem step227532 : Forces 13 101 12 [1,7,0,4,10,9,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320832⟩, True.intro⟩, step320833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320834 : Forces 13 101 13 [1,7,0,4,10,9,0,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320835 : Forces 13 101 13 [1,7,12,4,10,9,0,11,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320836 : Forces 13 101 13 [1,7,0,4,10,9,12,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step320837 : Forces 13 101 13 [1,7,0,4,10,9,0,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227533 : Forces 13 101 12 [1,7,0,4,10,9,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320836⟩, True.intro⟩, True.intro⟩, step320837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227534 : Forces 13 101 12 [1,7,0,4,10,9,0,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149241 : Forces 13 101 11 [1,7,0,4,10,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227532⟩, step227533⟩, True.intro⟩, step227534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227535 : Forces 13 101 12 [1,7,0,4,0,9,10,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step227536 : Forces 13 101 12 [1,7,11,4,0,9,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step320838 : Forces 13 101 13 [1,7,0,4,11,9,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320839 : Forces 13 101 13 [1,7,12,4,11,9,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step388793 : Forces 13 101 14 [1,7,0,4,11,9,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388794 : Forces 13 101 14 [1,7,13,4,11,9,10,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step388795 : Forces 13 101 14 [1,7,0,4,11,9,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320840 : Forces 13 101 13 [1,7,0,4,11,9,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step388793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320841 : Forces 13 101 13 [1,7,0,4,11,9,10,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227537 : Forces 13 101 12 [1,7,0,4,11,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320840⟩, True.intro⟩, step320841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320842 : Forces 13 101 13 [1,7,0,4,0,9,10,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320843 : Forces 13 101 13 [1,7,12,4,0,9,10,11,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320844 : Forces 13 101 13 [1,7,0,4,12,9,10,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320845 : Forces 13 101 13 [1,7,0,4,0,9,10,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227538 : Forces 13 101 12 [1,7,0,4,0,9,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320843⟩, True.intro⟩, step320844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320846 : Forces 13 101 13 [1,7,0,4,0,9,10,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320847 : Forces 13 101 13 [1,7,12,4,0,9,10,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320848 : Forces 13 101 13 [1,7,0,4,12,9,10,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320849 : Forces 13 101 13 [1,7,0,4,0,9,10,12,6,11,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step227539 : Forces 13 101 12 [1,7,0,4,0,9,10,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step320846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320847⟩, True.intro⟩, step320848⟩, True.intro⟩, True.intro⟩, step320849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149242 : Forces 13 101 11 [1,7,0,4,0,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227536⟩, True.intro⟩, step227537⟩, True.intro⟩, True.intro⟩, step227538⟩, True.intro⟩, step227539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227540 : Forces 13 101 12 [1,7,0,4,0,9,0,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320850 : Forces 13 101 13 [1,7,11,4,0,9,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320851 : Forces 13 101 13 [1,7,11,4,12,9,0,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320852 : Forces 13 101 13 [1,7,11,4,0,9,12,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step320853 : Forces 13 101 13 [1,7,11,4,0,9,0,10,6,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227541 : Forces 13 101 12 [1,7,11,4,0,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320851⟩, True.intro⟩, step320852⟩, True.intro⟩, True.intro⟩, step320853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320854 : Forces 13 101 13 [1,7,0,4,11,9,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320855 : Forces 13 101 13 [1,7,12,4,11,9,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step388796 : Forces 13 101 14 [1,7,0,4,11,9,12,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388797 : Forces 13 101 14 [1,7,13,4,11,9,12,10,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step388798 : Forces 13 101 14 [1,7,0,4,11,9,12,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step320856 : Forces 13 101 13 [1,7,0,4,11,9,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step388796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320857 : Forces 13 101 13 [1,7,0,4,11,9,0,10,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227542 : Forces 13 101 12 [1,7,0,4,11,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320856⟩, True.intro⟩, True.intro⟩, step320857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320858 : Forces 13 101 13 [1,7,0,4,0,9,11,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320859 : Forces 13 101 13 [1,7,12,4,0,9,11,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320860 : Forces 13 101 13 [1,7,0,4,12,9,11,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320861 : Forces 13 101 13 [1,7,0,4,0,9,11,10,6,12,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step227543 : Forces 13 101 12 [1,7,0,4,0,9,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320859⟩, True.intro⟩, step320860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227544 : Forces 13 101 12 [1,7,0,4,0,9,0,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149243 : Forces 13 101 11 [1,7,0,4,0,9,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step227540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227541⟩, True.intro⟩, step227542⟩, True.intro⟩, step227543⟩, True.intro⟩, True.intro⟩, step227544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149244 : Forces 13 101 11 [1,7,0,4,0,9,0,0,6,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x65320e61e39482c418820c2),(1,p 0x4d11ce61a314824318818c2)] ?_
  decide +kernel

theorem step87396 : Forces 13 101 10 [1,7,0,4,0,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149240⟩, True.intro⟩, step149241⟩, True.intro⟩, step149242⟩, step149243⟩, True.intro⟩, step149244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149245 : Forces 13 101 11 [1,7,0,4,0,0,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227545 : Forces 13 101 12 [1,7,10,4,0,0,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step227546 : Forces 13 101 12 [1,7,10,4,11,0,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step320862 : Forces 13 101 13 [1,7,10,4,0,11,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320863 : Forces 13 101 13 [1,7,10,4,12,11,9,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step320864 : Forces 13 101 13 [1,7,10,4,0,11,9,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step320865 : Forces 13 101 13 [1,7,10,4,0,11,9,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227547 : Forces 13 101 12 [1,7,10,4,0,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320863⟩, True.intro⟩, True.intro⟩, step320864⟩, True.intro⟩, step320865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227548 : Forces 13 101 12 [1,7,10,4,0,0,9,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step227549 : Forces 13 101 12 [1,7,10,4,0,0,9,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149246 : Forces 13 101 11 [1,7,10,4,0,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227546⟩, step227547⟩, True.intro⟩, step227548⟩, True.intro⟩, step227549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227550 : Forces 13 101 12 [1,7,0,4,10,0,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227551 : Forces 13 101 12 [1,7,11,4,10,0,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step320866 : Forces 13 101 13 [1,7,0,4,10,11,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320867 : Forces 13 101 13 [1,7,12,4,10,11,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step320868 : Forces 13 101 13 [1,7,0,4,10,11,9,12,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320869 : Forces 13 101 13 [1,7,0,4,10,11,9,0,6,12,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step227552 : Forces 13 101 12 [1,7,0,4,10,11,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320868⟩, True.intro⟩, step320869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320870 : Forces 13 101 13 [1,7,0,4,10,0,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320871 : Forces 13 101 13 [1,7,12,4,10,0,9,11,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step320872 : Forces 13 101 13 [1,7,0,4,10,12,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320873 : Forces 13 101 13 [1,7,0,4,10,0,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227553 : Forces 13 101 12 [1,7,0,4,10,0,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320871⟩, True.intro⟩, True.intro⟩, step320872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227554 : Forces 13 101 12 [1,7,0,4,10,0,9,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149247 : Forces 13 101 11 [1,7,0,4,10,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227551⟩, True.intro⟩, True.intro⟩, step227552⟩, True.intro⟩, step227553⟩, True.intro⟩, step227554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227555 : Forces 13 101 12 [1,7,0,4,0,10,9,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step227556 : Forces 13 101 12 [1,7,11,4,0,10,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step320874 : Forces 13 101 13 [1,7,0,4,11,10,9,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320875 : Forces 13 101 13 [1,7,12,4,11,10,9,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320876 : Forces 13 101 13 [1,7,0,4,11,10,9,12,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320877 : Forces 13 101 13 [1,7,0,4,11,10,9,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227557 : Forces 13 101 12 [1,7,0,4,11,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step320874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320876⟩, True.intro⟩, step320877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320878 : Forces 13 101 13 [1,7,0,4,0,10,9,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320879 : Forces 13 101 13 [1,7,12,4,0,10,9,11,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step320880 : Forces 13 101 13 [1,7,0,4,12,10,9,11,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320881 : Forces 13 101 13 [1,7,0,4,0,10,9,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227558 : Forces 13 101 12 [1,7,0,4,0,10,9,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step320878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320879⟩, True.intro⟩, step320880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320882 : Forces 13 101 13 [1,7,0,4,0,10,9,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320883 : Forces 13 101 13 [1,7,12,4,0,10,9,0,6,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320884 : Forces 13 101 13 [1,7,0,4,12,10,9,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step320885 : Forces 13 101 13 [1,7,0,4,0,10,9,12,6,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227559 : Forces 13 101 12 [1,7,0,4,0,10,9,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step320882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320883⟩, True.intro⟩, step320884⟩, True.intro⟩, True.intro⟩, step320885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149248 : Forces 13 101 11 [1,7,0,4,0,10,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step227555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227556⟩, True.intro⟩, step227557⟩, True.intro⟩, True.intro⟩, step227558⟩, True.intro⟩, step227559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227560 : Forces 13 101 12 [1,7,0,4,0,0,9,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227561 : Forces 13 101 12 [1,7,11,4,0,0,9,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step320886 : Forces 13 101 13 [1,7,0,4,11,0,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320887 : Forces 13 101 13 [1,7,12,4,11,0,9,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step388799 : Forces 13 101 14 [1,7,0,4,11,12,9,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388800 : Forces 13 101 14 [1,7,13,4,11,12,9,10,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step388801 : Forces 13 101 14 [1,7,0,4,11,12,9,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step320888 : Forces 13 101 13 [1,7,0,4,11,12,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step388799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320889 : Forces 13 101 13 [1,7,0,4,11,0,9,10,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227562 : Forces 13 101 12 [1,7,0,4,11,0,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320887⟩, True.intro⟩, True.intro⟩, step320888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320890 : Forces 13 101 13 [1,7,0,4,0,11,9,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320891 : Forces 13 101 13 [1,7,12,4,0,11,9,10,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320892 : Forces 13 101 13 [1,7,0,4,12,11,9,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320893 : Forces 13 101 13 [1,7,0,4,0,11,9,10,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step227563 : Forces 13 101 12 [1,7,0,4,0,11,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step320890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320891⟩, True.intro⟩, step320892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227564 : Forces 13 101 12 [1,7,0,4,0,0,9,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149249 : Forces 13 101 11 [1,7,0,4,0,0,9,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step227560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227561⟩, True.intro⟩, step227562⟩, step227563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227565 : Forces 13 101 12 [1,7,0,4,0,0,9,0,6,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227566 : Forces 13 101 12 [1,7,11,4,0,0,9,0,6,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227567 : Forces 13 101 12 [1,7,0,4,11,0,9,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step320894 : Forces 13 101 13 [1,7,0,4,0,11,9,0,6,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320895 : Forces 13 101 13 [1,7,12,4,0,11,9,0,6,10,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step320896 : Forces 13 101 13 [1,7,0,4,12,11,9,0,6,10,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step320897 : Forces 13 101 13 [1,7,0,4,0,11,9,12,6,10,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step227568 : Forces 13 101 12 [1,7,0,4,0,11,9,0,6,10,3,2] [] Required := by
  refine splitGap ?_ step320894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320895⟩, True.intro⟩, step320896⟩, True.intro⟩, True.intro⟩, step320897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227569 : Forces 13 101 12 [1,7,0,4,0,0,9,11,6,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149250 : Forces 13 101 11 [1,7,0,4,0,0,9,0,6,10,3,2] [] Required := by
  refine splitGap ?_ step227565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227566⟩, True.intro⟩, step227567⟩, step227568⟩, True.intro⟩, step227569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87397 : Forces 13 101 10 [1,7,0,4,0,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step149245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149246⟩, True.intro⟩, step149247⟩, step149248⟩, True.intro⟩, step149249⟩, True.intro⟩, step149250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149251 : Forces 13 101 11 [1,7,0,4,0,0,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step227570 : Forces 13 101 12 [1,7,10,4,0,0,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step227571 : Forces 13 101 12 [1,7,10,4,11,0,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320898 : Forces 13 101 13 [1,7,10,4,0,11,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320899 : Forces 13 101 13 [1,7,10,4,12,11,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48c520992730739439c8),(555,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step320900 : Forces 13 101 13 [1,7,10,4,0,11,12,9,6,0,3,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step320901 : Forces 13 101 13 [1,7,10,4,0,11,0,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227572 : Forces 13 101 12 [1,7,10,4,0,11,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320899⟩, True.intro⟩, step320900⟩, True.intro⟩, True.intro⟩, step320901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320902 : Forces 13 101 13 [1,7,10,4,0,0,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step320903 : Forces 13 101 13 [1,7,10,4,12,0,11,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step388802 : Forces 13 101 14 [1,7,10,4,0,12,11,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388803 : Forces 13 101 14 [1,7,10,4,13,12,11,9,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step388804 : Forces 13 101 14 [1,7,10,4,0,12,11,9,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step320904 : Forces 13 101 13 [1,7,10,4,0,12,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step388802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320905 : Forces 13 101 13 [1,7,10,4,0,0,11,9,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227573 : Forces 13 101 12 [1,7,10,4,0,0,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320903⟩, step320904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227574 : Forces 13 101 12 [1,7,10,4,0,0,0,9,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149252 : Forces 13 101 11 [1,7,10,4,0,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step227570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227571⟩, step227572⟩, step227573⟩, True.intro⟩, True.intro⟩, step227574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227575 : Forces 13 101 12 [1,7,0,4,10,0,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227576 : Forces 13 101 12 [1,7,11,4,10,0,0,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step320906 : Forces 13 101 13 [1,7,0,4,10,11,0,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320907 : Forces 13 101 13 [1,7,12,4,10,11,0,9,6,0,3,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48c520992730739439c8),(555,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step320908 : Forces 13 101 13 [1,7,0,4,10,11,12,9,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step320909 : Forces 13 101 13 [1,7,0,4,10,11,0,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227577 : Forces 13 101 12 [1,7,0,4,10,11,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320908⟩, True.intro⟩, True.intro⟩, step320909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320910 : Forces 13 101 13 [1,7,0,4,10,0,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320911 : Forces 13 101 13 [1,7,12,4,10,0,11,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step320912 : Forces 13 101 13 [1,7,0,4,10,12,11,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320913 : Forces 13 101 13 [1,7,0,4,10,0,11,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227578 : Forces 13 101 12 [1,7,0,4,10,0,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320911⟩, True.intro⟩, True.intro⟩, step320912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227579 : Forces 13 101 12 [1,7,0,4,10,0,0,9,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149253 : Forces 13 101 11 [1,7,0,4,10,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step227575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227576⟩, True.intro⟩, True.intro⟩, step227577⟩, step227578⟩, True.intro⟩, True.intro⟩, step227579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227580 : Forces 13 101 12 [1,7,0,4,0,10,0,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227581 : Forces 13 101 12 [1,7,11,4,0,10,0,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227582 : Forces 13 101 12 [1,7,0,4,11,10,0,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320914 : Forces 13 101 13 [1,7,0,4,0,10,11,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320915 : Forces 13 101 13 [1,7,12,4,0,10,11,9,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step320916 : Forces 13 101 13 [1,7,0,4,12,10,11,9,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320917 : Forces 13 101 13 [1,7,0,4,0,10,11,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227583 : Forces 13 101 12 [1,7,0,4,0,10,11,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320915⟩, True.intro⟩, step320916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227584 : Forces 13 101 12 [1,7,0,4,0,10,0,9,6,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step149254 : Forces 13 101 11 [1,7,0,4,0,10,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step227580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227581⟩, True.intro⟩, step227582⟩, True.intro⟩, step227583⟩, True.intro⟩, True.intro⟩, step227584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227585 : Forces 13 101 12 [1,7,0,4,0,0,10,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227586 : Forces 13 101 12 [1,7,11,4,0,0,10,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227587 : Forces 13 101 12 [1,7,0,4,11,0,10,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320918 : Forces 13 101 13 [1,7,0,4,0,11,10,9,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320919 : Forces 13 101 13 [1,7,12,4,0,11,10,9,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step388805 : Forces 13 101 14 [1,7,0,4,12,11,10,9,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388806 : Forces 13 101 14 [1,7,13,4,12,11,10,9,6,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step388807 : Forces 13 101 14 [1,7,0,4,12,11,10,9,6,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step320920 : Forces 13 101 13 [1,7,0,4,12,11,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step388805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320921 : Forces 13 101 13 [1,7,0,4,0,11,10,9,6,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227588 : Forces 13 101 12 [1,7,0,4,0,11,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step320918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320919⟩, True.intro⟩, step320920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227589 : Forces 13 101 12 [1,7,0,4,0,0,10,9,6,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149255 : Forces 13 101 11 [1,7,0,4,0,0,10,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step227585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227586⟩, True.intro⟩, step227587⟩, step227588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149256 : Forces 13 101 11 [1,7,0,4,0,0,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87398 : Forces 13 101 10 [1,7,0,4,0,0,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step149251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149252⟩, True.intro⟩, step149253⟩, step149254⟩, step149255⟩, True.intro⟩, True.intro⟩, step149256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87399 : Forces 13 101 10 [1,7,0,4,0,0,0,0,6,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0xca689e31482c418820c2),(1053,p 0x9a279a314824418820c2),(2632,p 0x2279a294a)] ?_
  decide +kernel

theorem step42245 : Forces 13 101 9 [1,7,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87394⟩, True.intro⟩, step87395⟩, step87396⟩, step87397⟩, step87398⟩, True.intro⟩, step87399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19115 : Forces 13 101 8 [1,7,0,4,0,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42245
  decide +kernel

theorem step19116 : Forces 13 101 8 [1,0,7,4,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca699e394818a3162882),(333,p 0x64c5249a699a314814a3122082),(333,p 0x64c5249a689a314814a3122082),(334,p 0x44f18c60a1082)] ?_
  decide +kernel

end Pure13L101
