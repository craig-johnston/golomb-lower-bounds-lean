import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89954 : Forces 13 101 10 [1,6,8,0,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step152865 : Forces 13 101 11 [1,6,8,9,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step233731 : Forces 13 101 12 [1,6,8,9,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step328846 : Forces 13 101 13 [1,6,8,9,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step328847 : Forces 13 101 13 [1,6,8,9,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step394488 : Forces 13 101 14 [1,6,8,9,10,11,0,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394489 : Forces 13 101 14 [1,6,8,9,10,11,13,12,4,0,3,2] [] Required := by
  refine collision 0 4 5 7 24 ?_
  decide +kernel

theorem step394490 : Forces 13 101 14 [1,6,8,9,10,11,0,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328848 : Forces 13 101 13 [1,6,8,9,10,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394489⟩, True.intro⟩, True.intro⟩, step394490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328849 : Forces 13 101 13 [1,6,8,9,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233732 : Forces 13 101 12 [1,6,8,9,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328847⟩, step328848⟩, True.intro⟩, step328849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328850 : Forces 13 101 13 [1,6,8,9,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328851 : Forces 13 101 13 [1,6,8,9,10,12,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step328852 : Forces 13 101 13 [1,6,8,9,10,0,11,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step328853 : Forces 13 101 13 [1,6,8,9,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233733 : Forces 13 101 12 [1,6,8,9,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328851⟩, True.intro⟩, step328852⟩, True.intro⟩, step328853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233734 : Forces 13 101 12 [1,6,8,9,10,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233735 : Forces 13 101 12 [1,6,8,9,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152866 : Forces 13 101 11 [1,6,8,9,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233732⟩, step233733⟩, step233734⟩, True.intro⟩, step233735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233736 : Forces 13 101 12 [1,6,8,9,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step328854 : Forces 13 101 13 [1,6,8,9,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step394491 : Forces 13 101 14 [1,6,8,9,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394492 : Forces 13 101 14 [1,6,8,9,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394493 : Forces 13 101 14 [1,6,8,9,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step328855 : Forces 13 101 13 [1,6,8,9,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394492⟩, True.intro⟩, step394493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394494 : Forces 13 101 14 [1,6,8,9,11,10,0,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394495 : Forces 13 101 14 [1,6,8,9,11,10,13,12,4,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step394496 : Forces 13 101 14 [1,6,8,9,11,10,0,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328856 : Forces 13 101 13 [1,6,8,9,11,10,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394495⟩, True.intro⟩, True.intro⟩, step394496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328857 : Forces 13 101 13 [1,6,8,9,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233737 : Forces 13 101 12 [1,6,8,9,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328855⟩, step328856⟩, True.intro⟩, step328857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328858 : Forces 13 101 13 [1,6,8,9,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step328859 : Forces 13 101 13 [1,6,8,9,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step328860 : Forces 13 101 13 [1,6,8,9,0,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step328861 : Forces 13 101 13 [1,6,8,9,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233738 : Forces 13 101 12 [1,6,8,9,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328859⟩, True.intro⟩, True.intro⟩, step328860⟩, True.intro⟩, step328861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233739 : Forces 13 101 12 [1,6,8,9,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233740 : Forces 13 101 12 [1,6,8,9,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152867 : Forces 13 101 11 [1,6,8,9,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233737⟩, True.intro⟩, step233738⟩, step233739⟩, True.intro⟩, step233740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233741 : Forces 13 101 12 [1,6,8,9,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step328862 : Forces 13 101 13 [1,6,8,9,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328863 : Forces 13 101 13 [1,6,8,9,11,12,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step394497 : Forces 13 101 14 [1,6,8,9,11,0,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394498 : Forces 13 101 14 [1,6,8,9,11,13,10,12,4,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step394499 : Forces 13 101 14 [1,6,8,9,11,0,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328864 : Forces 13 101 13 [1,6,8,9,11,0,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328865 : Forces 13 101 13 [1,6,8,9,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233742 : Forces 13 101 12 [1,6,8,9,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328863⟩, True.intro⟩, step328864⟩, True.intro⟩, step328865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328866 : Forces 13 101 13 [1,6,8,9,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step328867 : Forces 13 101 13 [1,6,8,9,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394500 : Forces 13 101 14 [1,6,8,9,0,11,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step394501 : Forces 13 101 14 [1,6,8,9,13,11,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step394502 : Forces 13 101 14 [1,6,8,9,0,11,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328868 : Forces 13 101 13 [1,6,8,9,0,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328869 : Forces 13 101 13 [1,6,8,9,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233743 : Forces 13 101 12 [1,6,8,9,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328867⟩, True.intro⟩, True.intro⟩, step328868⟩, True.intro⟩, step328869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233744 : Forces 13 101 12 [1,6,8,9,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233745 : Forces 13 101 12 [1,6,8,9,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152868 : Forces 13 101 11 [1,6,8,9,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233742⟩, step233743⟩, True.intro⟩, step233744⟩, True.intro⟩, step233745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152869 : Forces 13 101 11 [1,6,8,9,0,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152870 : Forces 13 101 11 [1,6,8,9,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89955 : Forces 13 101 10 [1,6,8,9,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152866⟩, step152867⟩, step152868⟩, step152869⟩, True.intro⟩, step152870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152871 : Forces 13 101 11 [1,6,8,0,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step233746 : Forces 13 101 12 [1,6,8,10,9,0,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step328870 : Forces 13 101 13 [1,6,8,10,9,11,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step394503 : Forces 13 101 14 [1,6,8,10,9,11,12,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394504 : Forces 13 101 14 [1,6,8,10,9,11,12,13,4,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step394505 : Forces 13 101 14 [1,6,8,10,9,11,12,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328871 : Forces 13 101 13 [1,6,8,10,9,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394504⟩, True.intro⟩, step394505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394506 : Forces 13 101 14 [1,6,8,10,9,11,0,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394507 : Forces 13 101 14 [1,6,8,10,9,11,13,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step394508 : Forces 13 101 14 [1,6,8,10,9,11,0,12,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328872 : Forces 13 101 13 [1,6,8,10,9,11,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394507⟩, True.intro⟩, True.intro⟩, step394508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328873 : Forces 13 101 13 [1,6,8,10,9,11,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233747 : Forces 13 101 12 [1,6,8,10,9,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328871⟩, step328872⟩, True.intro⟩, step328873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328874 : Forces 13 101 13 [1,6,8,10,9,0,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394509 : Forces 13 101 14 [1,6,8,10,9,12,11,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394510 : Forces 13 101 14 [1,6,8,10,9,12,11,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step394511 : Forces 13 101 14 [1,6,8,10,9,12,11,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328875 : Forces 13 101 13 [1,6,8,10,9,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394510⟩, True.intro⟩, step394511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328876 : Forces 13 101 13 [1,6,8,10,9,0,11,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step328877 : Forces 13 101 13 [1,6,8,10,9,0,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233748 : Forces 13 101 12 [1,6,8,10,9,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328875⟩, True.intro⟩, step328876⟩, True.intro⟩, step328877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233749 : Forces 13 101 12 [1,6,8,10,9,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233750 : Forces 13 101 12 [1,6,8,10,9,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152872 : Forces 13 101 11 [1,6,8,10,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233747⟩, step233748⟩, step233749⟩, True.intro⟩, step233750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233751 : Forces 13 101 12 [1,6,8,0,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step233752 : Forces 13 101 12 [1,6,8,11,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step328878 : Forces 13 101 13 [1,6,8,0,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step328879 : Forces 13 101 13 [1,6,8,12,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394512 : Forces 13 101 14 [1,6,8,0,9,10,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394513 : Forces 13 101 14 [1,6,8,13,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394514 : Forces 13 101 14 [1,6,8,0,9,10,11,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328880 : Forces 13 101 13 [1,6,8,0,9,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328881 : Forces 13 101 13 [1,6,8,0,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233753 : Forces 13 101 12 [1,6,8,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328880⟩, True.intro⟩, step328881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233754 : Forces 13 101 12 [1,6,8,0,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233755 : Forces 13 101 12 [1,6,8,0,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152873 : Forces 13 101 11 [1,6,8,0,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233752⟩, True.intro⟩, True.intro⟩, step233753⟩, step233754⟩, True.intro⟩, step233755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233756 : Forces 13 101 12 [1,6,8,0,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step328882 : Forces 13 101 13 [1,6,8,11,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394515 : Forces 13 101 14 [1,6,8,11,9,12,10,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394516 : Forces 13 101 14 [1,6,8,11,9,12,10,13,4,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step394517 : Forces 13 101 14 [1,6,8,11,9,12,10,0,4,13,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step328883 : Forces 13 101 13 [1,6,8,11,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394516⟩, True.intro⟩, step394517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328884 : Forces 13 101 13 [1,6,8,11,9,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step328885 : Forces 13 101 13 [1,6,8,11,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233757 : Forces 13 101 12 [1,6,8,11,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328883⟩, True.intro⟩, step328884⟩, True.intro⟩, step328885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328886 : Forces 13 101 13 [1,6,8,0,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step328887 : Forces 13 101 13 [1,6,8,12,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394518 : Forces 13 101 14 [1,6,8,0,9,11,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394519 : Forces 13 101 14 [1,6,8,13,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step394520 : Forces 13 101 14 [1,6,8,0,9,11,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328888 : Forces 13 101 13 [1,6,8,0,9,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328889 : Forces 13 101 13 [1,6,8,0,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233758 : Forces 13 101 12 [1,6,8,0,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328888⟩, True.intro⟩, step328889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233759 : Forces 13 101 12 [1,6,8,0,9,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233760 : Forces 13 101 12 [1,6,8,0,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152874 : Forces 13 101 11 [1,6,8,0,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233757⟩, True.intro⟩, step233758⟩, True.intro⟩, step233759⟩, True.intro⟩, step233760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152875 : Forces 13 101 11 [1,6,8,0,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152876 : Forces 13 101 11 [1,6,8,0,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89956 : Forces 13 101 10 [1,6,8,0,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152872⟩, True.intro⟩, step152873⟩, step152874⟩, step152875⟩, True.intro⟩, step152876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152877 : Forces 13 101 11 [1,6,8,0,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step233761 : Forces 13 101 12 [1,6,8,10,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step328890 : Forces 13 101 13 [1,6,8,10,11,9,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step328891 : Forces 13 101 13 [1,6,8,10,11,9,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394521 : Forces 13 101 14 [1,6,8,10,11,9,0,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394522 : Forces 13 101 14 [1,6,8,10,11,9,13,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step394523 : Forces 13 101 14 [1,6,8,10,11,9,0,12,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328892 : Forces 13 101 13 [1,6,8,10,11,9,0,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394522⟩, True.intro⟩, True.intro⟩, step394523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328893 : Forces 13 101 13 [1,6,8,10,11,9,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233762 : Forces 13 101 12 [1,6,8,10,11,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328891⟩, step328892⟩, True.intro⟩, step328893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328894 : Forces 13 101 13 [1,6,8,10,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step394524 : Forces 13 101 14 [1,6,8,10,12,9,11,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394525 : Forces 13 101 14 [1,6,8,10,12,9,11,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step394526 : Forces 13 101 14 [1,6,8,10,12,9,11,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328895 : Forces 13 101 13 [1,6,8,10,12,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394525⟩, True.intro⟩, step394526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394527 : Forces 13 101 14 [1,6,8,10,0,9,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step394528 : Forces 13 101 14 [1,6,8,10,13,9,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step394529 : Forces 13 101 14 [1,6,8,10,0,9,11,12,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328896 : Forces 13 101 13 [1,6,8,10,0,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328897 : Forces 13 101 13 [1,6,8,10,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233763 : Forces 13 101 12 [1,6,8,10,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328895⟩, True.intro⟩, True.intro⟩, step328896⟩, True.intro⟩, step328897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233764 : Forces 13 101 12 [1,6,8,10,0,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233765 : Forces 13 101 12 [1,6,8,10,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152878 : Forces 13 101 11 [1,6,8,10,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233762⟩, True.intro⟩, step233763⟩, step233764⟩, True.intro⟩, step233765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233766 : Forces 13 101 12 [1,6,8,0,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step233767 : Forces 13 101 12 [1,6,8,11,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step328898 : Forces 13 101 13 [1,6,8,0,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step328899 : Forces 13 101 13 [1,6,8,12,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step394530 : Forces 13 101 14 [1,6,8,0,10,9,11,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394531 : Forces 13 101 14 [1,6,8,13,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394532 : Forces 13 101 14 [1,6,8,0,10,9,11,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328900 : Forces 13 101 13 [1,6,8,0,10,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328901 : Forces 13 101 13 [1,6,8,0,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233768 : Forces 13 101 12 [1,6,8,0,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328900⟩, True.intro⟩, step328901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233769 : Forces 13 101 12 [1,6,8,0,10,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233770 : Forces 13 101 12 [1,6,8,0,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152879 : Forces 13 101 11 [1,6,8,0,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233767⟩, True.intro⟩, True.intro⟩, step233768⟩, step233769⟩, True.intro⟩, step233770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233771 : Forces 13 101 12 [1,6,8,0,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step233772 : Forces 13 101 12 [1,6,8,11,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step328902 : Forces 13 101 13 [1,6,8,0,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step328903 : Forces 13 101 13 [1,6,8,12,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step394533 : Forces 13 101 14 [1,6,8,0,11,9,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450430 : Forces 13 101 18 [1,6,8,13,11,9,10,12,4,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450431 : Forces 13 101 18 [1,6,8,13,11,9,10,12,4,17,3,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step448860 : Forces 13 101 17 [1,6,8,13,11,9,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step450430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443040 : Forces 13 101 16 [1,6,8,13,11,9,10,12,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448860
  decide +kernel

theorem step428410 : Forces 13 101 15 [1,6,8,13,11,9,10,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step443040
  decide +kernel

theorem step394534 : Forces 13 101 14 [1,6,8,13,11,9,10,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step428410
  decide +kernel

theorem step394535 : Forces 13 101 14 [1,6,8,0,11,9,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step328904 : Forces 13 101 13 [1,6,8,0,11,9,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328905 : Forces 13 101 13 [1,6,8,0,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233773 : Forces 13 101 12 [1,6,8,0,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328904⟩, True.intro⟩, step328905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233774 : Forces 13 101 12 [1,6,8,0,0,9,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233775 : Forces 13 101 12 [1,6,8,0,0,9,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152880 : Forces 13 101 11 [1,6,8,0,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233772⟩, step233773⟩, True.intro⟩, True.intro⟩, step233774⟩, True.intro⟩, step233775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152881 : Forces 13 101 11 [1,6,8,0,0,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152882 : Forces 13 101 11 [1,6,8,0,0,9,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89957 : Forces 13 101 10 [1,6,8,0,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152878⟩, step152879⟩, True.intro⟩, step152880⟩, step152881⟩, True.intro⟩, step152882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152883 : Forces 13 101 11 [1,6,8,0,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step233776 : Forces 13 101 12 [1,6,8,10,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step328906 : Forces 13 101 13 [1,6,8,10,11,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328907 : Forces 13 101 13 [1,6,8,10,11,12,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step328908 : Forces 13 101 13 [1,6,8,10,11,0,9,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step328909 : Forces 13 101 13 [1,6,8,10,11,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233777 : Forces 13 101 12 [1,6,8,10,11,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328907⟩, True.intro⟩, step328908⟩, True.intro⟩, step328909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328910 : Forces 13 101 13 [1,6,8,10,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step394536 : Forces 13 101 14 [1,6,8,10,12,11,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394537 : Forces 13 101 14 [1,6,8,10,12,11,9,13,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step394538 : Forces 13 101 14 [1,6,8,10,12,11,9,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328911 : Forces 13 101 13 [1,6,8,10,12,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394537⟩, True.intro⟩, step394538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328912 : Forces 13 101 13 [1,6,8,10,0,11,9,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step328913 : Forces 13 101 13 [1,6,8,10,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233778 : Forces 13 101 12 [1,6,8,10,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328911⟩, True.intro⟩, True.intro⟩, step328912⟩, True.intro⟩, step328913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233779 : Forces 13 101 12 [1,6,8,10,0,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233780 : Forces 13 101 12 [1,6,8,10,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152884 : Forces 13 101 11 [1,6,8,10,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233777⟩, step233778⟩, True.intro⟩, step233779⟩, True.intro⟩, step233780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233781 : Forces 13 101 12 [1,6,8,0,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step328914 : Forces 13 101 13 [1,6,8,11,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328915 : Forces 13 101 13 [1,6,8,11,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step328916 : Forces 13 101 13 [1,6,8,11,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step328917 : Forces 13 101 13 [1,6,8,11,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233782 : Forces 13 101 12 [1,6,8,11,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328915⟩, True.intro⟩, step328916⟩, True.intro⟩, step328917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328918 : Forces 13 101 13 [1,6,8,0,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step328919 : Forces 13 101 13 [1,6,8,12,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step328920 : Forces 13 101 13 [1,6,8,0,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step328921 : Forces 13 101 13 [1,6,8,0,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233783 : Forces 13 101 12 [1,6,8,0,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328920⟩, True.intro⟩, step328921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233784 : Forces 13 101 12 [1,6,8,0,10,0,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233785 : Forces 13 101 12 [1,6,8,0,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152885 : Forces 13 101 11 [1,6,8,0,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233782⟩, True.intro⟩, step233783⟩, True.intro⟩, step233784⟩, True.intro⟩, step233785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233786 : Forces 13 101 12 [1,6,8,0,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step233787 : Forces 13 101 12 [1,6,8,11,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step328922 : Forces 13 101 13 [1,6,8,0,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step394539 : Forces 13 101 14 [1,6,8,12,11,10,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394540 : Forces 13 101 14 [1,6,8,12,11,10,9,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step394541 : Forces 13 101 14 [1,6,8,12,11,10,9,0,4,13,3,2] [] Required := by
  refine collision 2 4 8 11 20 ?_
  decide +kernel

theorem step328923 : Forces 13 101 13 [1,6,8,12,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394540⟩, True.intro⟩, step394541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328924 : Forces 13 101 13 [1,6,8,0,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step328925 : Forces 13 101 13 [1,6,8,0,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233788 : Forces 13 101 12 [1,6,8,0,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328924⟩, True.intro⟩, step328925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233789 : Forces 13 101 12 [1,6,8,0,0,10,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step233790 : Forces 13 101 12 [1,6,8,0,0,10,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152886 : Forces 13 101 11 [1,6,8,0,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233787⟩, step233788⟩, True.intro⟩, True.intro⟩, step233789⟩, True.intro⟩, step233790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152887 : Forces 13 101 11 [1,6,8,0,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152888 : Forces 13 101 11 [1,6,8,0,0,0,9,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89958 : Forces 13 101 10 [1,6,8,0,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152884⟩, step152885⟩, step152886⟩, True.intro⟩, step152887⟩, True.intro⟩, step152888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152889 : Forces 13 101 11 [1,6,8,0,0,0,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step152890 : Forces 13 101 11 [1,6,8,10,0,0,0,9,4,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step233791 : Forces 13 101 12 [1,6,8,0,10,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step233792 : Forces 13 101 12 [1,6,8,11,10,0,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step328926 : Forces 13 101 13 [1,6,8,0,10,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328927 : Forces 13 101 13 [1,6,8,12,10,11,0,9,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step328928 : Forces 13 101 13 [1,6,8,0,10,11,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step328929 : Forces 13 101 13 [1,6,8,0,10,11,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233793 : Forces 13 101 12 [1,6,8,0,10,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328927⟩, True.intro⟩, True.intro⟩, step328928⟩, True.intro⟩, True.intro⟩, step328929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328930 : Forces 13 101 13 [1,6,8,0,10,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328931 : Forces 13 101 13 [1,6,8,12,10,0,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step448861 : Forces 13 101 17 [1,6,8,0,10,12,11,9,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448862 : Forces 13 101 17 [1,6,8,16,10,12,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step448863 : Forces 13 101 17 [1,6,8,0,10,12,11,9,4,16,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step443041 : Forces 13 101 16 [1,6,8,0,10,12,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step448861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428411 : Forces 13 101 15 [1,6,8,0,10,12,11,9,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step443041
  decide +kernel

theorem step394542 : Forces 13 101 14 [1,6,8,0,10,12,11,9,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step428411
  decide +kernel

theorem step328932 : Forces 13 101 13 [1,6,8,0,10,12,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394542
  decide +kernel

theorem step328933 : Forces 13 101 13 [1,6,8,0,10,0,11,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233794 : Forces 13 101 12 [1,6,8,0,10,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328931⟩, True.intro⟩, step328932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233795 : Forces 13 101 12 [1,6,8,0,10,0,0,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152891 : Forces 13 101 11 [1,6,8,0,10,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233792⟩, True.intro⟩, step233793⟩, step233794⟩, True.intro⟩, True.intro⟩, step233795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233796 : Forces 13 101 12 [1,6,8,0,0,10,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step328934 : Forces 13 101 13 [1,6,8,11,0,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328935 : Forces 13 101 13 [1,6,8,11,12,10,0,9,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step328936 : Forces 13 101 13 [1,6,8,11,0,10,12,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step328937 : Forces 13 101 13 [1,6,8,11,0,10,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233797 : Forces 13 101 12 [1,6,8,11,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328935⟩, True.intro⟩, step328936⟩, True.intro⟩, True.intro⟩, step328937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328938 : Forces 13 101 13 [1,6,8,0,11,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448864 : Forces 13 101 17 [1,6,8,12,11,10,0,9,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448865 : Forces 13 101 17 [1,6,8,12,11,10,16,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 26 ?_
  decide +kernel

theorem step448866 : Forces 13 101 17 [1,6,8,12,11,10,0,9,4,16,3,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step443042 : Forces 13 101 16 [1,6,8,12,11,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step448864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448865⟩, True.intro⟩, True.intro⟩, step448866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428412 : Forces 13 101 15 [1,6,8,12,11,10,0,9,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step443042
  decide +kernel

theorem step394543 : Forces 13 101 14 [1,6,8,12,11,10,0,9,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step428412
  decide +kernel

theorem step328939 : Forces 13 101 13 [1,6,8,12,11,10,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394543
  decide +kernel

theorem step328940 : Forces 13 101 13 [1,6,8,0,11,10,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step328941 : Forces 13 101 13 [1,6,8,0,11,10,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233798 : Forces 13 101 12 [1,6,8,0,11,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328939⟩, True.intro⟩, True.intro⟩, step328940⟩, True.intro⟩, True.intro⟩, step328941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328942 : Forces 13 101 13 [1,6,8,0,0,10,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step328943 : Forces 13 101 13 [1,6,8,12,0,10,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step448867 : Forces 13 101 17 [1,6,8,0,12,10,11,9,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448868 : Forces 13 101 17 [1,6,8,16,12,10,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step448869 : Forces 13 101 17 [1,6,8,0,12,10,11,9,4,16,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step443043 : Forces 13 101 16 [1,6,8,0,12,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step448867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428413 : Forces 13 101 15 [1,6,8,0,12,10,11,9,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step443043
  decide +kernel

theorem step394544 : Forces 13 101 14 [1,6,8,0,12,10,11,9,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step428413
  decide +kernel

theorem step328944 : Forces 13 101 13 [1,6,8,0,12,10,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394544
  decide +kernel

theorem step328945 : Forces 13 101 13 [1,6,8,0,0,10,11,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233799 : Forces 13 101 12 [1,6,8,0,0,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328943⟩, step328944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233800 : Forces 13 101 12 [1,6,8,0,0,10,0,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152892 : Forces 13 101 11 [1,6,8,0,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233797⟩, step233798⟩, True.intro⟩, step233799⟩, True.intro⟩, True.intro⟩, step233800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233801 : Forces 13 101 12 [1,6,8,0,0,0,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step233802 : Forces 13 101 12 [1,6,8,11,0,0,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step328946 : Forces 13 101 13 [1,6,8,0,11,0,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328947 : Forces 13 101 13 [1,6,8,12,11,0,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step328948 : Forces 13 101 13 [1,6,8,0,11,12,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step328949 : Forces 13 101 13 [1,6,8,0,11,0,10,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233803 : Forces 13 101 12 [1,6,8,0,11,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328947⟩, True.intro⟩, step328948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328950 : Forces 13 101 13 [1,6,8,0,0,11,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step328951 : Forces 13 101 13 [1,6,8,12,0,11,10,9,4,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481a2948),(5714,p 0x294a)] ?_
  decide +kernel

theorem step328952 : Forces 13 101 13 [1,6,8,0,12,11,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step328953 : Forces 13 101 13 [1,6,8,0,0,11,10,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step233804 : Forces 13 101 12 [1,6,8,0,0,11,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step328950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328951⟩, step328952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233805 : Forces 13 101 12 [1,6,8,0,0,0,10,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152893 : Forces 13 101 11 [1,6,8,0,0,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233802⟩, step233803⟩, step233804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152894 : Forces 13 101 11 [1,6,8,0,0,0,0,9,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89959 : Forces 13 101 10 [1,6,8,0,0,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step152889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152890⟩, step152891⟩, step152892⟩, step152893⟩, True.intro⟩, True.intro⟩, step152894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89960 : Forces 13 101 10 [1,6,8,0,0,0,0,0,4,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step43297 : Forces 13 101 9 [1,6,8,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89955⟩, step89956⟩, step89957⟩, step89958⟩, step89959⟩, True.intro⟩, step89960⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
