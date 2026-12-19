import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99434 : Forces 13 101 10 [3,5,7,0,0,1,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step99435 : Forces 13 101 10 [3,5,7,9,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x6574d120e61a3148),(1,p 0x6534d120e61a3148)] ?_
  decide +kernel

theorem step99436 : Forces 13 101 10 [3,5,7,0,9,1,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(154,p 0x32cb2992730939478e41862083102),(615,p 0x32cb2992730839468c41862083102),(462,p 0x194d13c73982108),(1231,p 0xaa689e39cc),(461,p 0xaa64210)] ?_
  decide +kernel

theorem step99437 : Forces 13 101 10 [3,5,7,0,0,1,9,0,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x5d321081a2108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step165560 : Forces 13 101 11 [3,5,7,0,0,1,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165561 : Forces 13 101 11 [3,5,7,10,0,1,0,9,0,0,4,2] [] Required := by
  refine priced 10001 [(769,p 0x32b92941120e61e3148),(769,p 0x32b92941120e61a3148),(770,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step165562 : Forces 13 101 11 [3,5,7,0,10,1,0,9,0,0,4,2] [] Required := by
  refine priced 9998 [(588,p 0x1964c4a0992730839478c41862083102),(1765,p 0xba64a503c73982108),(588,p 0x2e4a523c73982108)] ?_
  decide +kernel

theorem step165563 : Forces 13 101 11 [3,5,7,0,0,1,10,9,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x25291a2108),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step252850 : Forces 13 101 12 [3,5,7,0,0,1,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step403784 : Forces 13 101 14 [3,5,7,11,0,1,0,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step403785 : Forces 13 101 14 [3,5,7,11,13,1,0,9,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step403786 : Forces 13 101 14 [3,5,7,11,0,1,13,9,10,0,4,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step403787 : Forces 13 101 14 [3,5,7,11,0,1,0,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348861 : Forces 13 101 13 [3,5,7,11,0,1,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step403784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403785⟩, True.intro⟩, step403786⟩, True.intro⟩, True.intro⟩, step403787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252851 : Forces 13 101 12 [3,5,7,11,0,1,0,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348861
  decide +kernel

theorem step252852 : Forces 13 101 12 [3,5,7,0,11,1,0,9,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step252853 : Forces 13 101 12 [3,5,7,0,0,1,11,9,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step252854 : Forces 13 101 12 [3,5,7,0,0,1,0,9,10,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165564 : Forces 13 101 11 [3,5,7,0,0,1,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step252850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252851⟩, step252852⟩, True.intro⟩, step252853⟩, True.intro⟩, True.intro⟩, step252854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165565 : Forces 13 101 11 [3,5,7,0,0,1,0,9,0,10,4,2] [] Required := by
  refine priced 9998 [(1034,p 0xc96941120e61e68841842082102),(345,p 0xa92941120e61a68841842082102),(1724,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step99438 : Forces 13 101 10 [3,5,7,0,0,1,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165561⟩, step165562⟩, True.intro⟩, step165563⟩, True.intro⟩, step165564⟩, step165565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165566 : Forces 13 101 11 [3,5,7,0,0,1,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step165567 : Forces 13 101 11 [3,5,7,10,0,1,0,0,9,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step165568 : Forces 13 101 11 [3,5,7,0,10,1,0,0,9,0,4,2] [] Required := by
  refine priced 10000 [(625,p 0x19314932992730939478c41862083102),(208,p 0xc96a4933c73982108),(1042,p 0x16a5133c73982108),(625,p 0x16a5113c73982108)] ?_
  decide +kernel

theorem step165569 : Forces 13 101 11 [3,5,7,0,0,1,10,0,9,0,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step252855 : Forces 13 101 12 [3,5,7,0,0,1,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step403788 : Forces 13 101 14 [3,5,7,11,0,1,0,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step403789 : Forces 13 101 14 [3,5,7,11,13,1,0,10,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step403790 : Forces 13 101 14 [3,5,7,11,0,1,13,10,9,0,4,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step403791 : Forces 13 101 14 [3,5,7,11,0,1,0,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348862 : Forces 13 101 13 [3,5,7,11,0,1,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step403788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403789⟩, True.intro⟩, step403790⟩, True.intro⟩, True.intro⟩, step403791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252856 : Forces 13 101 12 [3,5,7,11,0,1,0,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step348862
  decide +kernel

theorem step252857 : Forces 13 101 12 [3,5,7,0,11,1,0,10,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step252858 : Forces 13 101 12 [3,5,7,0,0,1,11,10,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step252859 : Forces 13 101 12 [3,5,7,0,0,1,0,10,9,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165570 : Forces 13 101 11 [3,5,7,0,0,1,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step252855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252856⟩, step252857⟩, True.intro⟩, step252858⟩, True.intro⟩, True.intro⟩, step252859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165571 : Forces 13 101 11 [3,5,7,0,0,1,0,0,9,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step99439 : Forces 13 101 10 [3,5,7,0,0,1,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165567⟩, step165568⟩, True.intro⟩, step165569⟩, step165570⟩, True.intro⟩, step165571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99440 : Forces 13 101 10 [3,5,7,0,0,1,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48803 : Forces 13 101 9 [3,5,7,0,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step99434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99435⟩, step99436⟩, True.intro⟩, step99437⟩, step99438⟩, step99439⟩, step99440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21426 : Forces 13 101 8 [3,5,7,0,0,1,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48803
  decide +kernel

theorem step99441 : Forces 13 101 10 [3,5,0,7,0,1,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99442 : Forces 13 101 10 [3,5,9,7,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6554d120e61a3148)] ?_
  decide +kernel

theorem step99443 : Forces 13 101 10 [3,5,0,7,9,1,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step252860 : Forces 13 101 12 [3,5,0,7,0,1,9,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step252861 : Forces 13 101 12 [3,5,11,7,0,1,9,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step252862 : Forces 13 101 12 [3,5,0,7,11,1,9,0,0,0,4,2] [] Required := by
  refine priced 5 [(1,p 0x6554c841c420c24418818c2),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step348863 : Forces 13 101 13 [3,5,0,7,0,1,9,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348864 : Forces 13 101 13 [3,5,12,7,0,1,9,11,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step348865 : Forces 13 101 13 [3,5,0,7,12,1,9,11,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step348866 : Forces 13 101 13 [3,5,0,7,0,1,9,11,12,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step403792 : Forces 13 101 14 [3,5,0,7,0,1,9,11,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403793 : Forces 13 101 14 [3,5,13,7,0,1,9,11,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step403794 : Forces 13 101 14 [3,5,0,7,13,1,9,11,0,12,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step432069 : Forces 13 101 15 [3,5,0,7,0,1,9,11,13,12,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432070 : Forces 13 101 15 [3,5,14,7,0,1,9,11,13,12,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step432071 : Forces 13 101 15 [3,5,0,7,14,1,9,11,13,12,4,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step403795 : Forces 13 101 14 [3,5,0,7,0,1,9,11,13,12,4,2] [] Required := by
  refine splitGap ?_ step432069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432070⟩, True.intro⟩, step432071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348867 : Forces 13 101 13 [3,5,0,7,0,1,9,11,0,12,4,2] [] Required := by
  refine splitGap ?_ step403792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403793⟩, True.intro⟩, step403794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252863 : Forces 13 101 12 [3,5,0,7,0,1,9,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step348863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348864⟩, True.intro⟩, step348865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348866⟩, step348867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252864 : Forces 13 101 12 [3,5,0,7,0,1,9,0,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step348868 : Forces 13 101 13 [3,5,0,7,0,1,9,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step348869 : Forces 13 101 13 [3,5,12,7,0,1,9,0,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348870 : Forces 13 101 13 [3,5,0,7,12,1,9,0,0,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step403796 : Forces 13 101 14 [3,5,0,7,0,1,9,12,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403797 : Forces 13 101 14 [3,5,13,7,0,1,9,12,0,11,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step403798 : Forces 13 101 14 [3,5,0,7,13,1,9,12,0,11,4,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step432072 : Forces 13 101 15 [3,5,0,7,0,1,9,12,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432073 : Forces 13 101 15 [3,5,14,7,0,1,9,12,13,11,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step432074 : Forces 13 101 15 [3,5,0,7,14,1,9,12,13,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step403799 : Forces 13 101 14 [3,5,0,7,0,1,9,12,13,11,4,2] [] Required := by
  refine splitGap ?_ step432072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432073⟩, True.intro⟩, step432074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348871 : Forces 13 101 13 [3,5,0,7,0,1,9,12,0,11,4,2] [] Required := by
  refine splitGap ?_ step403796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403797⟩, True.intro⟩, step403798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348872 : Forces 13 101 13 [3,5,0,7,0,1,9,0,12,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252865 : Forces 13 101 12 [3,5,0,7,0,1,9,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step348868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348869⟩, True.intro⟩, step348870⟩, True.intro⟩, True.intro⟩, step348871⟩, step348872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165572 : Forces 13 101 11 [3,5,0,7,0,1,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step252860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252861⟩, True.intro⟩, step252862⟩, True.intro⟩, True.intro⟩, step252863⟩, step252864⟩, step252865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99444 : Forces 13 101 10 [3,5,0,7,0,1,9,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step165572
  decide +kernel

theorem step165573 : Forces 13 101 11 [3,5,0,7,0,1,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165574 : Forces 13 101 11 [3,5,10,7,0,1,0,9,0,0,4,2] [] Required := by
  refine priced 10001 [(769,p 0x32b92941120e61e3148),(769,p 0x32b92941120e61a3148),(770,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step165575 : Forces 13 101 11 [3,5,0,7,10,1,0,9,0,0,4,2] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348873 : Forces 13 101 13 [3,5,0,7,0,1,10,9,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348874 : Forces 13 101 13 [3,5,12,7,0,1,10,9,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step348875 : Forces 13 101 13 [3,5,0,7,12,1,10,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step403800 : Forces 13 101 14 [3,5,0,7,0,1,10,9,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403801 : Forces 13 101 14 [3,5,13,7,0,1,10,9,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step403802 : Forces 13 101 14 [3,5,0,7,13,1,10,9,12,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step403803 : Forces 13 101 14 [3,5,0,7,0,1,10,9,12,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348876 : Forces 13 101 13 [3,5,0,7,0,1,10,9,12,0,4,2] [] Required := by
  refine splitGap ?_ step403800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403801⟩, True.intro⟩, step403802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403804 : Forces 13 101 14 [3,5,0,7,0,1,10,9,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403805 : Forces 13 101 14 [3,5,13,7,0,1,10,9,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step403806 : Forces 13 101 14 [3,5,0,7,13,1,10,9,0,12,4,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step432075 : Forces 13 101 15 [3,5,0,7,0,1,10,9,13,12,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432076 : Forces 13 101 15 [3,5,14,7,0,1,10,9,13,12,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step432077 : Forces 13 101 15 [3,5,0,7,14,1,10,9,13,12,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step403807 : Forces 13 101 14 [3,5,0,7,0,1,10,9,13,12,4,2] [] Required := by
  refine splitGap ?_ step432075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432076⟩, True.intro⟩, step432077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348877 : Forces 13 101 13 [3,5,0,7,0,1,10,9,0,12,4,2] [] Required := by
  refine splitGap ?_ step403804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403805⟩, True.intro⟩, step403806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252866 : Forces 13 101 12 [3,5,0,7,0,1,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step348873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348874⟩, True.intro⟩, step348875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348876⟩, step348877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165576 : Forces 13 101 11 [3,5,0,7,0,1,10,9,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step252866
  decide +kernel

theorem step252867 : Forces 13 101 12 [3,5,0,7,0,1,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252868 : Forces 13 101 12 [3,5,11,7,0,1,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252869 : Forces 13 101 12 [3,5,0,7,11,1,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step403808 : Forces 13 101 14 [3,5,0,7,0,1,11,9,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403809 : Forces 13 101 14 [3,5,13,7,0,1,11,9,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step403810 : Forces 13 101 14 [3,5,0,7,13,1,11,9,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step403811 : Forces 13 101 14 [3,5,0,7,0,1,11,9,10,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348878 : Forces 13 101 13 [3,5,0,7,0,1,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step403808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403809⟩, True.intro⟩, step403810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252870 : Forces 13 101 12 [3,5,0,7,0,1,11,9,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step348878
  decide +kernel

theorem step348879 : Forces 13 101 13 [3,5,0,7,0,1,0,9,10,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348880 : Forces 13 101 13 [3,5,12,7,0,1,0,9,10,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348881 : Forces 13 101 13 [3,5,0,7,12,1,0,9,10,11,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step348882 : Forces 13 101 13 [3,5,0,7,0,1,12,9,10,11,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step252871 : Forces 13 101 12 [3,5,0,7,0,1,0,9,10,11,4,2] [] Required := by
  refine splitGap ?_ step348879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348880⟩, True.intro⟩, step348881⟩, True.intro⟩, step348882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165577 : Forces 13 101 11 [3,5,0,7,0,1,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step252867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252868⟩, True.intro⟩, step252869⟩, True.intro⟩, step252870⟩, True.intro⟩, True.intro⟩, step252871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252872 : Forces 13 101 12 [3,5,0,7,0,1,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252873 : Forces 13 101 12 [3,5,11,7,0,1,0,9,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step403812 : Forces 13 101 14 [3,5,0,7,11,1,0,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403813 : Forces 13 101 14 [3,5,13,7,11,1,0,9,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step403814 : Forces 13 101 14 [3,5,0,7,11,1,13,9,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step444498 : Forces 13 101 16 [3,5,0,7,11,1,0,9,13,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step444499 : Forces 13 101 16 [3,5,15,7,11,1,0,9,13,10,4,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step444500 : Forces 13 101 16 [3,5,0,7,11,1,15,9,13,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step432078 : Forces 13 101 15 [3,5,0,7,11,1,0,9,13,10,4,2] [] Required := by
  refine splitGap ?_ step444498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403815 : Forces 13 101 14 [3,5,0,7,11,1,0,9,13,10,4,2] [] Required := by
  refine advance 9 11 ?_ step432078
  decide +kernel

theorem step348883 : Forces 13 101 13 [3,5,0,7,11,1,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step403812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403814⟩, True.intro⟩, step403815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252874 : Forces 13 101 12 [3,5,0,7,11,1,0,9,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step348883
  decide +kernel

theorem step403816 : Forces 13 101 14 [3,5,0,7,0,1,11,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403817 : Forces 13 101 14 [3,5,13,7,0,1,11,9,0,10,4,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step403818 : Forces 13 101 14 [3,5,0,7,13,1,11,9,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403819 : Forces 13 101 14 [3,5,0,7,0,1,11,9,13,10,4,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step348884 : Forces 13 101 13 [3,5,0,7,0,1,11,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step403816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403817⟩, True.intro⟩, step403818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252875 : Forces 13 101 12 [3,5,0,7,0,1,11,9,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step348884
  decide +kernel

theorem step348885 : Forces 13 101 13 [3,5,0,7,0,1,0,9,11,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348886 : Forces 13 101 13 [3,5,12,7,0,1,0,9,11,10,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step348887 : Forces 13 101 13 [3,5,0,7,12,1,0,9,11,10,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step348888 : Forces 13 101 13 [3,5,0,7,0,1,12,9,11,10,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step252876 : Forces 13 101 12 [3,5,0,7,0,1,0,9,11,10,4,2] [] Required := by
  refine splitGap ?_ step348885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348886⟩, True.intro⟩, step348887⟩, True.intro⟩, step348888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165578 : Forces 13 101 11 [3,5,0,7,0,1,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step252872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252873⟩, True.intro⟩, step252874⟩, True.intro⟩, step252875⟩, True.intro⟩, step252876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99445 : Forces 13 101 10 [3,5,0,7,0,1,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step165573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165574⟩, True.intro⟩, step165575⟩, True.intro⟩, step165576⟩, True.intro⟩, step165577⟩, step165578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165579 : Forces 13 101 11 [3,5,0,7,0,1,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165580 : Forces 13 101 11 [3,5,10,7,0,1,0,0,9,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step165581 : Forces 13 101 11 [3,5,0,7,10,1,0,0,9,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x19314932992730839441c834618830c2),(2,p 0x19314932992730839439c834618820c2),(2,p 0xc98a49344839839ca24318818c2),(1,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step165582 : Forces 13 101 11 [3,5,0,7,0,1,10,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step252877 : Forces 13 101 12 [3,5,0,7,0,1,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252878 : Forces 13 101 12 [3,5,11,7,0,1,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252879 : Forces 13 101 12 [3,5,0,7,11,1,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step403820 : Forces 13 101 14 [3,5,0,7,0,1,11,10,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403821 : Forces 13 101 14 [3,5,13,7,0,1,11,10,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step403822 : Forces 13 101 14 [3,5,0,7,13,1,11,10,9,0,4,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step403823 : Forces 13 101 14 [3,5,0,7,0,1,11,10,9,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348889 : Forces 13 101 13 [3,5,0,7,0,1,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step403820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403821⟩, True.intro⟩, step403822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252880 : Forces 13 101 12 [3,5,0,7,0,1,11,10,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step348889
  decide +kernel

theorem step252881 : Forces 13 101 12 [3,5,0,7,0,1,0,10,9,11,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165583 : Forces 13 101 11 [3,5,0,7,0,1,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step252877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252878⟩, True.intro⟩, step252879⟩, True.intro⟩, step252880⟩, True.intro⟩, True.intro⟩, step252881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165584 : Forces 13 101 11 [3,5,0,7,0,1,0,0,9,10,4,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99446 : Forces 13 101 10 [3,5,0,7,0,1,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step165579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165580⟩, True.intro⟩, step165581⟩, True.intro⟩, step165582⟩, step165583⟩, True.intro⟩, step165584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165585 : Forces 13 101 11 [3,5,0,7,0,1,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165586 : Forces 13 101 11 [3,5,10,7,0,1,0,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step165587 : Forces 13 101 11 [3,5,0,7,10,1,0,0,0,9,4,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2890730839439c834618830c2),(2941,p 0x4d13c739818c6)] ?_
  decide +kernel

theorem step165588 : Forces 13 101 11 [3,5,0,7,0,1,10,0,0,9,4,2] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e314824418818c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step252882 : Forces 13 101 12 [3,5,0,7,0,1,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252883 : Forces 13 101 12 [3,5,11,7,0,1,0,10,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step252884 : Forces 13 101 12 [3,5,0,7,11,1,0,10,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0x64c4a0992730839439c834618830c2),(2000,p 0x4a523c739818c6),(1333,p 0x4a52)] ?_
  decide +kernel

theorem step432079 : Forces 13 101 15 [3,5,0,7,0,1,11,10,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step432080 : Forces 13 101 15 [3,5,14,7,0,1,11,10,0,9,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step432081 : Forces 13 101 15 [3,5,0,7,14,1,11,10,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step449263 : Forces 13 101 17 [3,5,0,7,0,1,11,10,14,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step449264 : Forces 13 101 17 [3,5,16,7,0,1,11,10,14,9,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step449265 : Forces 13 101 17 [3,5,0,7,16,1,11,10,14,9,4,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step444501 : Forces 13 101 16 [3,5,0,7,0,1,11,10,14,9,4,2] [] Required := by
  refine splitGap ?_ step449263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449264⟩, True.intro⟩, step449265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432082 : Forces 13 101 15 [3,5,0,7,0,1,11,10,14,9,4,2] [] Required := by
  refine advance 9 12 ?_ step444501
  decide +kernel

theorem step403824 : Forces 13 101 14 [3,5,0,7,0,1,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step432079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432080⟩, True.intro⟩, step432081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348890 : Forces 13 101 13 [3,5,0,7,0,1,11,10,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step403824
  decide +kernel

theorem step252885 : Forces 13 101 12 [3,5,0,7,0,1,11,10,0,9,4,2] [] Required := by
  refine advance 5 7 ?_ step348890
  decide +kernel

theorem step252886 : Forces 13 101 12 [3,5,0,7,0,1,0,10,11,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165589 : Forces 13 101 11 [3,5,0,7,0,1,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step252882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252883⟩, True.intro⟩, step252884⟩, True.intro⟩, step252885⟩, True.intro⟩, step252886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165590 : Forces 13 101 11 [3,5,0,7,0,1,0,0,10,9,4,2] [] Required := by
  refine priced 25 [(1,p 0x65324e622394834418820c2),(1,p 0x55120e61e394824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step99447 : Forces 13 101 10 [3,5,0,7,0,1,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step165585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165586⟩, True.intro⟩, step165587⟩, True.intro⟩, step165588⟩, step165589⟩, step165590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48804 : Forces 13 101 9 [3,5,0,7,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step99441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99442⟩, True.intro⟩, step99443⟩, True.intro⟩, step99444⟩, step99445⟩, step99446⟩, step99447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21427 : Forces 13 101 8 [3,5,0,7,0,1,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48804
  decide +kernel

theorem step21428 : Forces 13 101 8 [3,5,0,0,7,1,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step21429 : Forces 13 101 8 [3,5,0,0,0,1,7,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

end Pure13L101
