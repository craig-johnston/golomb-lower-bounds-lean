import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step137959 : Forces 13 101 11 [1,4,0,0,0,3,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137960 : Forces 13 101 11 [1,4,10,0,0,3,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step214844 : Forces 13 101 12 [1,4,0,10,0,3,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307519 : Forces 13 101 13 [1,4,11,10,0,3,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307520 : Forces 13 101 13 [1,4,11,10,12,3,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307521 : Forces 13 101 13 [1,4,11,10,0,3,12,8,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step307522 : Forces 13 101 13 [1,4,11,10,0,3,0,8,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step214845 : Forces 13 101 12 [1,4,11,10,0,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step307519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307520⟩, True.intro⟩, step307521⟩, True.intro⟩, True.intro⟩, step307522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214846 : Forces 13 101 12 [1,4,0,10,11,3,0,8,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214847 : Forces 13 101 12 [1,4,0,10,0,3,11,8,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step214848 : Forces 13 101 12 [1,4,0,10,0,3,0,8,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step137961 : Forces 13 101 11 [1,4,0,10,0,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step214844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214845⟩, True.intro⟩, step214846⟩, True.intro⟩, step214847⟩, True.intro⟩, True.intro⟩, step214848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214849 : Forces 13 101 12 [1,4,0,0,10,3,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step307523 : Forces 13 101 13 [1,4,11,0,10,3,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step307524 : Forces 13 101 13 [1,4,11,12,10,3,0,8,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307525 : Forces 13 101 13 [1,4,11,0,10,3,12,8,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step307526 : Forces 13 101 13 [1,4,11,0,10,3,0,8,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step214850 : Forces 13 101 12 [1,4,11,0,10,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step307523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307524⟩, True.intro⟩, True.intro⟩, step307525⟩, True.intro⟩, True.intro⟩, step307526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307527 : Forces 13 101 13 [1,4,0,11,10,3,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307528 : Forces 13 101 13 [1,4,12,11,10,3,0,8,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307529 : Forces 13 101 13 [1,4,0,11,10,3,12,8,6,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step307530 : Forces 13 101 13 [1,4,0,11,10,3,0,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step214851 : Forces 13 101 12 [1,4,0,11,10,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step307527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307529⟩, True.intro⟩, True.intro⟩, step307530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214852 : Forces 13 101 12 [1,4,0,0,10,3,11,8,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step307531 : Forces 13 101 13 [1,4,0,0,10,3,0,8,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step307532 : Forces 13 101 13 [1,4,12,0,10,3,0,8,6,11,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step307533 : Forces 13 101 13 [1,4,0,12,10,3,0,8,6,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step307534 : Forces 13 101 13 [1,4,0,0,10,3,12,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step214853 : Forces 13 101 12 [1,4,0,0,10,3,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step307531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307532⟩, step307533⟩, True.intro⟩, True.intro⟩, step307534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137962 : Forces 13 101 11 [1,4,0,0,10,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step214849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214850⟩, step214851⟩, True.intro⟩, True.intro⟩, step214852⟩, True.intro⟩, True.intro⟩, step214853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214854 : Forces 13 101 12 [1,4,0,0,0,3,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step214855 : Forces 13 101 12 [1,4,11,0,0,3,10,8,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e68841842082102),(2,p 0x294a1a2108)] ?_
  decide +kernel

theorem step307535 : Forces 13 101 13 [1,4,0,11,0,3,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307536 : Forces 13 101 13 [1,4,12,11,0,3,10,8,6,0,7,2] [] Required := by
  refine collision 1 4 5 9 27 ?_
  decide +kernel

theorem step307537 : Forces 13 101 13 [1,4,0,11,12,3,10,8,6,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step307538 : Forces 13 101 13 [1,4,0,11,0,3,10,8,6,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step214856 : Forces 13 101 12 [1,4,0,11,0,3,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step307535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307536⟩, True.intro⟩, step307537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214857 : Forces 13 101 12 [1,4,0,0,11,3,10,8,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214858 : Forces 13 101 12 [1,4,0,0,0,3,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step137963 : Forces 13 101 11 [1,4,0,0,0,3,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step214854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214855⟩, step214856⟩, step214857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137964 : Forces 13 101 11 [1,4,0,0,0,3,0,8,6,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step77713 : Forces 13 101 10 [1,4,0,0,0,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step137959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137960⟩, step137961⟩, step137962⟩, True.intro⟩, step137963⟩, True.intro⟩, True.intro⟩, step137964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36814 : Forces 13 101 9 [1,4,0,0,0,3,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77713
  decide +kernel

theorem step137965 : Forces 13 101 11 [1,4,0,0,0,3,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137966 : Forces 13 101 11 [1,4,10,0,0,3,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step214859 : Forces 13 101 12 [1,4,0,10,0,3,0,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214860 : Forces 13 101 12 [1,4,11,10,0,3,0,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step214861 : Forces 13 101 12 [1,4,0,10,11,3,0,0,6,8,7,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step214862 : Forces 13 101 12 [1,4,0,10,0,3,11,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step214863 : Forces 13 101 12 [1,4,0,10,0,3,0,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137967 : Forces 13 101 11 [1,4,0,10,0,3,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step214859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214860⟩, True.intro⟩, step214861⟩, True.intro⟩, step214862⟩, step214863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137968 : Forces 13 101 11 [1,4,0,0,10,3,0,0,6,8,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step137969 : Forces 13 101 11 [1,4,0,0,0,3,10,0,6,8,7,2] [] Required := by
  refine priced 20 [(2,p 0x54941c420c3cd24418820c2),(1,p 0x54841c420c3cd24318818c2),(1,p 0x26420e3cd24318818c2)] ?_
  decide +kernel

theorem step137970 : Forces 13 101 11 [1,4,0,0,0,3,0,10,6,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step77714 : Forces 13 101 10 [1,4,0,0,0,3,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step137965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137966⟩, step137967⟩, step137968⟩, True.intro⟩, step137969⟩, step137970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36815 : Forces 13 101 9 [1,4,0,0,0,3,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step77714
  decide +kernel

theorem step16460 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step36816 : Forces 13 101 9 [1,4,7,0,0,3,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step36817 : Forces 13 101 9 [1,4,7,8,0,3,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step36818 : Forces 13 101 9 [1,4,7,0,8,3,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step36819 : Forces 13 101 9 [1,4,7,0,0,3,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step77715 : Forces 13 101 10 [1,4,7,0,0,3,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77716 : Forces 13 101 10 [1,4,7,9,0,3,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77717 : Forces 13 101 10 [1,4,7,0,9,3,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77718 : Forces 13 101 10 [1,4,7,0,0,3,9,8,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77719 : Forces 13 101 10 [1,4,7,0,0,3,0,8,9,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77720 : Forces 13 101 10 [1,4,7,0,0,3,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36820 : Forces 13 101 9 [1,4,7,0,0,3,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step77715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77716⟩, step77717⟩, True.intro⟩, step77718⟩, True.intro⟩, step77719⟩, True.intro⟩, step77720⟩, True.intro⟩
  decide +kernel

theorem step77721 : Forces 13 101 10 [1,4,7,0,0,3,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step77722 : Forces 13 101 10 [1,4,7,9,0,3,0,0,8,6,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932a9473111ca40c51862883142),(111,p 0xc98b50c5a4aaa51cc3c62902946),(1667,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step77723 : Forces 13 101 10 [1,4,7,0,9,3,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77724 : Forces 13 101 10 [1,4,7,0,0,3,9,0,8,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77725 : Forces 13 101 10 [1,4,7,0,0,3,0,9,8,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77726 : Forces 13 101 10 [1,4,7,0,0,3,0,0,8,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36821 : Forces 13 101 9 [1,4,7,0,0,3,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step77721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77722⟩, step77723⟩, True.intro⟩, step77724⟩, step77725⟩, True.intro⟩, True.intro⟩, step77726⟩, True.intro⟩
  decide +kernel

theorem step36822 : Forces 13 101 9 [1,4,7,0,0,3,0,0,0,6,8,2] [] Required := by
  refine priced 9999 [(769,p 0x195d120e61e68841842082102),(769,p 0x5533c73986922106),(1539,p 0x4d13c73986922106),(769,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step16461 : Forces 13 101 8 [1,4,7,0,0,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step36816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36817⟩, step36818⟩, True.intro⟩, step36819⟩, step36820⟩, step36821⟩, True.intro⟩, step36822⟩, True.intro⟩
  decide +kernel

theorem step36823 : Forces 13 101 9 [1,4,0,7,0,3,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36824 : Forces 13 101 9 [1,4,8,7,0,3,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step36825 : Forces 13 101 9 [1,4,0,7,8,3,0,0,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step77727 : Forces 13 101 10 [1,4,0,7,0,3,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step77728 : Forces 13 101 10 [1,4,9,7,0,3,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step77729 : Forces 13 101 10 [1,4,0,7,9,3,8,0,0,6,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step137971 : Forces 13 101 11 [1,4,0,7,0,3,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137972 : Forces 13 101 11 [1,4,10,7,0,3,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step137973 : Forces 13 101 11 [1,4,0,7,10,3,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step137974 : Forces 13 101 11 [1,4,0,7,0,3,8,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step379945 : Forces 13 101 14 [1,4,0,7,0,3,8,9,0,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379946 : Forces 13 101 14 [1,4,13,7,0,3,8,9,0,6,10,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step379947 : Forces 13 101 14 [1,4,0,7,13,3,8,9,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step379948 : Forces 13 101 14 [1,4,0,7,0,3,8,9,13,6,10,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step307539 : Forces 13 101 13 [1,4,0,7,0,3,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step379945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379946⟩, True.intro⟩, step379947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214864 : Forces 13 101 12 [1,4,0,7,0,3,8,9,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step307539
  decide +kernel

theorem step137975 : Forces 13 101 11 [1,4,0,7,0,3,8,9,0,6,10,2] [] Required := by
  refine advance 5 7 ?_ step214864
  decide +kernel

theorem step77730 : Forces 13 101 10 [1,4,0,7,0,3,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step137971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137972⟩, True.intro⟩, step137973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137974⟩, True.intro⟩, step137975⟩, True.intro⟩
  decide +kernel

theorem step77731 : Forces 13 101 10 [1,4,0,7,0,3,8,0,9,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step77732 : Forces 13 101 10 [1,4,0,7,0,3,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36826 : Forces 13 101 9 [1,4,0,7,0,3,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step77727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77728⟩, True.intro⟩, step77729⟩, True.intro⟩, True.intro⟩, step77730⟩, step77731⟩, True.intro⟩, step77732⟩, True.intro⟩
  decide +kernel

theorem step77733 : Forces 13 101 10 [1,4,0,7,0,3,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77734 : Forces 13 101 10 [1,4,9,7,0,3,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77735 : Forces 13 101 10 [1,4,0,7,9,3,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step137976 : Forces 13 101 11 [1,4,0,7,0,3,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step137977 : Forces 13 101 11 [1,4,10,7,0,3,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step137978 : Forces 13 101 11 [1,4,0,7,10,3,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step137979 : Forces 13 101 11 [1,4,0,7,0,3,9,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step137980 : Forces 13 101 11 [1,4,0,7,0,3,9,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step77736 : Forces 13 101 10 [1,4,0,7,0,3,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step137976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137977⟩, True.intro⟩, step137978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137979⟩, True.intro⟩, step137980⟩, True.intro⟩
  decide +kernel

theorem step137981 : Forces 13 101 11 [1,4,0,7,0,3,0,8,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137982 : Forces 13 101 11 [1,4,10,7,0,3,0,8,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137983 : Forces 13 101 11 [1,4,0,7,10,3,0,8,9,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step137984 : Forces 13 101 11 [1,4,0,7,0,3,10,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step214865 : Forces 13 101 12 [1,4,0,7,0,3,0,8,9,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214866 : Forces 13 101 12 [1,4,11,7,0,3,0,8,9,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step214867 : Forces 13 101 12 [1,4,0,7,11,3,0,8,9,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step214868 : Forces 13 101 12 [1,4,0,7,0,3,11,8,9,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step137985 : Forces 13 101 11 [1,4,0,7,0,3,0,8,9,6,10,2] [] Required := by
  refine splitGap ?_ step214865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214866⟩, True.intro⟩, step214867⟩, True.intro⟩, step214868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77737 : Forces 13 101 10 [1,4,0,7,0,3,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step137981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137982⟩, True.intro⟩, step137983⟩, True.intro⟩, step137984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137985⟩, True.intro⟩
  decide +kernel

theorem step137986 : Forces 13 101 11 [1,4,0,7,0,3,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137987 : Forces 13 101 11 [1,4,10,7,0,3,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step137988 : Forces 13 101 11 [1,4,0,7,10,3,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step307540 : Forces 13 101 13 [1,4,0,7,0,3,10,8,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307541 : Forces 13 101 13 [1,4,12,7,0,3,10,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307542 : Forces 13 101 13 [1,4,0,7,12,3,10,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307543 : Forces 13 101 13 [1,4,0,7,0,3,10,8,12,6,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step214869 : Forces 13 101 12 [1,4,0,7,0,3,10,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step307540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307541⟩, True.intro⟩, step307542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137989 : Forces 13 101 11 [1,4,0,7,0,3,10,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step214869
  decide +kernel

theorem step307544 : Forces 13 101 13 [1,4,0,7,0,3,0,8,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307545 : Forces 13 101 13 [1,4,12,7,0,3,0,8,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307546 : Forces 13 101 13 [1,4,0,7,12,3,0,8,10,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307547 : Forces 13 101 13 [1,4,0,7,0,3,12,8,10,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step214870 : Forces 13 101 12 [1,4,0,7,0,3,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step307544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307545⟩, True.intro⟩, step307546⟩, True.intro⟩, step307547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137990 : Forces 13 101 11 [1,4,0,7,0,3,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step214870
  decide +kernel

theorem step77738 : Forces 13 101 10 [1,4,0,7,0,3,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step137986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137987⟩, True.intro⟩, step137988⟩, True.intro⟩, step137989⟩, True.intro⟩, step137990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36827 : Forces 13 101 9 [1,4,0,7,0,3,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step77733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77734⟩, True.intro⟩, step77735⟩, True.intro⟩, step77736⟩, True.intro⟩, step77737⟩, True.intro⟩, step77738⟩, True.intro⟩
  decide +kernel

theorem step77739 : Forces 13 101 10 [1,4,0,7,0,3,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77740 : Forces 13 101 10 [1,4,9,7,0,3,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step137991 : Forces 13 101 11 [1,4,0,7,9,3,0,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step137992 : Forces 13 101 11 [1,4,10,7,9,3,0,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step137993 : Forces 13 101 11 [1,4,0,7,9,3,10,0,8,6,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step137994 : Forces 13 101 11 [1,4,0,7,9,3,0,10,8,6,0,2] [] Required := by
  refine priced 9996 [(185,p 0x19316a18b48c5a0c98730a39449c834618830c2),(648,p 0x19316a18b48c5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step137995 : Forces 13 101 11 [1,4,0,7,9,3,0,0,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77741 : Forces 13 101 10 [1,4,0,7,9,3,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step137991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137993⟩, step137994⟩, True.intro⟩, True.intro⟩, step137995⟩, True.intro⟩
  decide +kernel

theorem step77742 : Forces 13 101 10 [1,4,0,7,0,3,9,0,8,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step77743 : Forces 13 101 10 [1,4,0,7,0,3,0,9,8,6,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step137996 : Forces 13 101 11 [1,4,0,7,0,3,0,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137997 : Forces 13 101 11 [1,4,10,7,0,3,0,0,8,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step137998 : Forces 13 101 11 [1,4,0,7,10,3,0,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step137999 : Forces 13 101 11 [1,4,0,7,0,3,10,0,8,6,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step138000 : Forces 13 101 11 [1,4,0,7,0,3,0,10,8,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step77744 : Forces 13 101 10 [1,4,0,7,0,3,0,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step137996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137997⟩, True.intro⟩, step137998⟩, True.intro⟩, step137999⟩, step138000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36828 : Forces 13 101 9 [1,4,0,7,0,3,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step77739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77740⟩, True.intro⟩, step77741⟩, True.intro⟩, step77742⟩, step77743⟩, True.intro⟩, True.intro⟩, step77744⟩, True.intro⟩
  decide +kernel

theorem step77745 : Forces 13 101 10 [1,4,0,7,0,3,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77746 : Forces 13 101 10 [1,4,9,7,0,3,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step77747 : Forces 13 101 10 [1,4,0,7,9,3,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step214871 : Forces 13 101 12 [1,4,0,7,0,3,9,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214872 : Forces 13 101 12 [1,4,11,7,0,3,9,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step214873 : Forces 13 101 12 [1,4,0,7,11,3,9,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step379949 : Forces 13 101 14 [1,4,0,7,0,3,9,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379950 : Forces 13 101 14 [1,4,13,7,0,3,9,11,0,6,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step379951 : Forces 13 101 14 [1,4,0,7,13,3,9,11,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step439223 : Forces 13 101 16 [1,4,0,7,0,3,9,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step439224 : Forces 13 101 16 [1,4,15,7,0,3,9,11,13,6,8,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step439225 : Forces 13 101 16 [1,4,0,7,15,3,9,11,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step419904 : Forces 13 101 15 [1,4,0,7,0,3,9,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step439223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439224⟩, True.intro⟩, step439225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379952 : Forces 13 101 14 [1,4,0,7,0,3,9,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step419904
  decide +kernel

theorem step307548 : Forces 13 101 13 [1,4,0,7,0,3,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step379949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379950⟩, True.intro⟩, step379951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214874 : Forces 13 101 12 [1,4,0,7,0,3,9,11,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step307548
  decide +kernel

theorem step379953 : Forces 13 101 14 [1,4,0,7,0,3,9,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379954 : Forces 13 101 14 [1,4,13,7,0,3,9,0,11,6,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step379955 : Forces 13 101 14 [1,4,0,7,13,3,9,0,11,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step379956 : Forces 13 101 14 [1,4,0,7,0,3,9,13,11,6,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step307549 : Forces 13 101 13 [1,4,0,7,0,3,9,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step379953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379954⟩, True.intro⟩, step379955⟩, True.intro⟩, True.intro⟩, step379956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214875 : Forces 13 101 12 [1,4,0,7,0,3,9,0,11,6,8,2] [] Required := by
  refine advance 5 7 ?_ step307549
  decide +kernel

theorem step138001 : Forces 13 101 11 [1,4,0,7,0,3,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step214871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214872⟩, True.intro⟩, step214873⟩, True.intro⟩, True.intro⟩, step214874⟩, step214875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77748 : Forces 13 101 10 [1,4,0,7,0,3,9,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step138001
  decide +kernel

theorem step214876 : Forces 13 101 12 [1,4,0,7,0,3,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214877 : Forces 13 101 12 [1,4,11,7,0,3,0,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step214878 : Forces 13 101 12 [1,4,0,7,11,3,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step214879 : Forces 13 101 12 [1,4,0,7,0,3,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step307550 : Forces 13 101 13 [1,4,0,7,0,3,0,9,11,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307551 : Forces 13 101 13 [1,4,12,7,0,3,0,9,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step379957 : Forces 13 101 14 [1,4,0,7,12,3,0,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step379958 : Forces 13 101 14 [1,4,13,7,12,3,0,9,11,6,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step379959 : Forces 13 101 14 [1,4,0,7,12,3,13,9,11,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step307552 : Forces 13 101 13 [1,4,0,7,12,3,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step379957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307553 : Forces 13 101 13 [1,4,0,7,0,3,12,9,11,6,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step214880 : Forces 13 101 12 [1,4,0,7,0,3,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step307550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307551⟩, True.intro⟩, step307552⟩, True.intro⟩, step307553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138002 : Forces 13 101 11 [1,4,0,7,0,3,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step214876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214877⟩, True.intro⟩, step214878⟩, True.intro⟩, step214879⟩, True.intro⟩, step214880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77749 : Forces 13 101 10 [1,4,0,7,0,3,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step138002
  decide +kernel

theorem step214881 : Forces 13 101 12 [1,4,0,7,0,3,0,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214882 : Forces 13 101 12 [1,4,11,7,0,3,0,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step214883 : Forces 13 101 12 [1,4,0,7,11,3,0,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step214884 : Forces 13 101 12 [1,4,0,7,0,3,11,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step307554 : Forces 13 101 13 [1,4,0,7,0,3,0,11,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307555 : Forces 13 101 13 [1,4,12,7,0,3,0,11,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step307556 : Forces 13 101 13 [1,4,0,7,12,3,0,11,9,6,8,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step307557 : Forces 13 101 13 [1,4,0,7,0,3,12,11,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step214885 : Forces 13 101 12 [1,4,0,7,0,3,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step307554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307555⟩, True.intro⟩, step307556⟩, True.intro⟩, step307557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138003 : Forces 13 101 11 [1,4,0,7,0,3,0,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step214881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214882⟩, True.intro⟩, step214883⟩, True.intro⟩, step214884⟩, step214885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77750 : Forces 13 101 10 [1,4,0,7,0,3,0,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step138003
  decide +kernel

theorem step36829 : Forces 13 101 9 [1,4,0,7,0,3,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step77745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77746⟩, True.intro⟩, step77747⟩, True.intro⟩, step77748⟩, step77749⟩, step77750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16462 : Forces 13 101 8 [1,4,0,7,0,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step36823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36824⟩, True.intro⟩, step36825⟩, True.intro⟩, step36826⟩, step36827⟩, step36828⟩, True.intro⟩, step36829⟩, True.intro⟩
  decide +kernel

end Pure13L101
