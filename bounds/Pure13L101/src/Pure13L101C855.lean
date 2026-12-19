import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32365 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step125878 : Forces 13 101 11 [1,3,8,0,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step125879 : Forces 13 101 11 [1,3,8,10,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step125880 : Forces 13 101 11 [1,3,8,0,10,5,0,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step125881 : Forces 13 101 11 [1,3,8,0,0,5,10,6,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x5494a45922106),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step125882 : Forces 13 101 11 [1,3,8,0,0,5,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step369416 : Forces 13 101 14 [1,3,8,0,0,5,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step369417 : Forces 13 101 14 [1,3,8,13,0,5,0,6,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step414351 : Forces 13 101 15 [1,3,8,0,13,5,0,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step436492 : Forces 13 101 16 [1,3,8,14,13,5,0,6,0,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436493 : Forces 13 101 16 [1,3,8,14,13,5,15,6,0,10,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step436494 : Forces 13 101 16 [1,3,8,14,13,5,0,6,15,10,7,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step414352 : Forces 13 101 15 [1,3,8,14,13,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step436492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436493⟩, True.intro⟩, step436494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414353 : Forces 13 101 15 [1,3,8,0,13,5,14,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step436495 : Forces 13 101 16 [1,3,8,0,13,5,0,6,14,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step436496 : Forces 13 101 16 [1,3,8,15,13,5,0,6,14,10,7,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step436497 : Forces 13 101 16 [1,3,8,0,13,5,15,6,14,10,7,2] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step414354 : Forces 13 101 15 [1,3,8,0,13,5,0,6,14,10,7,2] [] Required := by
  refine splitGap ?_ step436495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436496⟩, True.intro⟩, True.intro⟩, step436497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369418 : Forces 13 101 14 [1,3,8,0,13,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step414351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414352⟩, True.intro⟩, True.intro⟩, step414353⟩, True.intro⟩, step414354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369419 : Forces 13 101 14 [1,3,8,0,0,5,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step369420 : Forces 13 101 14 [1,3,8,0,0,5,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step289938 : Forces 13 101 13 [1,3,8,0,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step369416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369417⟩, step369418⟩, True.intro⟩, step369419⟩, True.intro⟩, step369420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199789 : Forces 13 101 12 [1,3,8,0,0,5,0,6,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step289938
  decide +kernel

theorem step125883 : Forces 13 101 11 [1,3,8,0,0,5,0,6,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step199789
  decide +kernel

theorem step69040 : Forces 13 101 10 [1,3,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step125878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125879⟩, step125880⟩, True.intro⟩, step125881⟩, True.intro⟩, step125882⟩, step125883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32366 : Forces 13 101 9 [1,3,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69040
  decide +kernel

theorem step125884 : Forces 13 101 11 [1,3,0,8,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125885 : Forces 13 101 11 [1,3,10,8,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step199790 : Forces 13 101 12 [1,3,0,8,10,5,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199791 : Forces 13 101 12 [1,3,11,8,10,5,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step289939 : Forces 13 101 13 [1,3,0,8,10,5,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289940 : Forces 13 101 13 [1,3,12,8,10,5,11,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step289941 : Forces 13 101 13 [1,3,0,8,10,5,11,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step369421 : Forces 13 101 14 [1,3,0,8,10,5,11,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step369422 : Forces 13 101 14 [1,3,13,8,10,5,11,6,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step369423 : Forces 13 101 14 [1,3,0,8,10,5,11,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step289942 : Forces 13 101 13 [1,3,0,8,10,5,11,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step369421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199792 : Forces 13 101 12 [1,3,0,8,10,5,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step289939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289941⟩, step289942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289943 : Forces 13 101 13 [1,3,0,8,10,5,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289944 : Forces 13 101 13 [1,3,12,8,10,5,0,6,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289945 : Forces 13 101 13 [1,3,0,8,10,5,12,6,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step289946 : Forces 13 101 13 [1,3,0,8,10,5,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step199793 : Forces 13 101 12 [1,3,0,8,10,5,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step289943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289945⟩, True.intro⟩, True.intro⟩, step289946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199794 : Forces 13 101 12 [1,3,0,8,10,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step125886 : Forces 13 101 11 [1,3,0,8,10,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199792⟩, True.intro⟩, step199793⟩, step199794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199795 : Forces 13 101 12 [1,3,0,8,0,5,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199796 : Forces 13 101 12 [1,3,11,8,0,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step199797 : Forces 13 101 12 [1,3,0,8,11,5,10,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step289947 : Forces 13 101 13 [1,3,0,8,0,5,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289948 : Forces 13 101 13 [1,3,12,8,0,5,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step289949 : Forces 13 101 13 [1,3,0,8,12,5,10,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289950 : Forces 13 101 13 [1,3,0,8,0,5,10,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199798 : Forces 13 101 12 [1,3,0,8,0,5,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step289947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289948⟩, True.intro⟩, step289949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289951 : Forces 13 101 13 [1,3,0,8,0,5,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289952 : Forces 13 101 13 [1,3,12,8,0,5,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step289953 : Forces 13 101 13 [1,3,0,8,12,5,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step289954 : Forces 13 101 13 [1,3,0,8,0,5,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199799 : Forces 13 101 12 [1,3,0,8,0,5,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step289951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289952⟩, True.intro⟩, step289953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125887 : Forces 13 101 11 [1,3,0,8,0,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199796⟩, True.intro⟩, step199797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199798⟩, step199799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199800 : Forces 13 101 12 [1,3,0,8,0,5,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289955 : Forces 13 101 13 [1,3,11,8,0,5,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step289956 : Forces 13 101 13 [1,3,11,8,12,5,0,6,10,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step289957 : Forces 13 101 13 [1,3,11,8,0,5,12,6,10,0,7,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step289958 : Forces 13 101 13 [1,3,11,8,0,5,0,6,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step199801 : Forces 13 101 12 [1,3,11,8,0,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step289955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289956⟩, True.intro⟩, step289957⟩, True.intro⟩, True.intro⟩, step289958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199802 : Forces 13 101 12 [1,3,0,8,11,5,0,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199803 : Forces 13 101 12 [1,3,0,8,0,5,11,6,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step289959 : Forces 13 101 13 [1,3,0,8,0,5,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289960 : Forces 13 101 13 [1,3,12,8,0,5,0,6,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step289961 : Forces 13 101 13 [1,3,0,8,12,5,0,6,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step289962 : Forces 13 101 13 [1,3,0,8,0,5,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199804 : Forces 13 101 12 [1,3,0,8,0,5,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step289959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289960⟩, True.intro⟩, step289961⟩, True.intro⟩, step289962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125888 : Forces 13 101 11 [1,3,0,8,0,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step199800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199801⟩, True.intro⟩, step199802⟩, True.intro⟩, step199803⟩, True.intro⟩, True.intro⟩, step199804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199805 : Forces 13 101 12 [1,3,0,8,0,5,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199806 : Forces 13 101 12 [1,3,11,8,0,5,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step199807 : Forces 13 101 12 [1,3,0,8,11,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step199808 : Forces 13 101 12 [1,3,0,8,0,5,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step199809 : Forces 13 101 12 [1,3,0,8,0,5,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125889 : Forces 13 101 11 [1,3,0,8,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step199805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199806⟩, True.intro⟩, step199807⟩, True.intro⟩, step199808⟩, True.intro⟩, step199809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69041 : Forces 13 101 10 [1,3,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step125884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125885⟩, True.intro⟩, step125886⟩, True.intro⟩, step125887⟩, True.intro⟩, step125888⟩, step125889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32367 : Forces 13 101 9 [1,3,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69041
  decide +kernel

theorem step125890 : Forces 13 101 11 [1,3,0,0,8,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125891 : Forces 13 101 11 [1,3,10,0,8,5,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step199810 : Forces 13 101 12 [1,3,0,10,8,5,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199811 : Forces 13 101 12 [1,3,11,10,8,5,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step289963 : Forces 13 101 13 [1,3,0,10,8,5,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289964 : Forces 13 101 13 [1,3,12,10,8,5,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step289965 : Forces 13 101 13 [1,3,0,10,8,5,11,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step414355 : Forces 13 101 15 [1,3,0,10,8,5,11,6,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414356 : Forces 13 101 15 [1,3,14,10,8,5,11,6,0,12,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step436498 : Forces 13 101 16 [1,3,0,10,8,5,11,6,14,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436499 : Forces 13 101 16 [1,3,15,10,8,5,11,6,14,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step414357 : Forces 13 101 15 [1,3,0,10,8,5,11,6,14,12,7,2] [] Required := by
  refine splitGap ?_ step436498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369424 : Forces 13 101 14 [1,3,0,10,8,5,11,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step414355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289966 : Forces 13 101 13 [1,3,0,10,8,5,11,6,0,12,7,2] [] Required := by
  refine advance 4 6 ?_ step369424
  decide +kernel

theorem step199812 : Forces 13 101 12 [1,3,0,10,8,5,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step289963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289965⟩, step289966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289967 : Forces 13 101 13 [1,3,0,10,8,5,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289968 : Forces 13 101 13 [1,3,12,10,8,5,0,6,11,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step289969 : Forces 13 101 13 [1,3,0,10,8,5,12,6,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step289970 : Forces 13 101 13 [1,3,0,10,8,5,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step199813 : Forces 13 101 12 [1,3,0,10,8,5,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step289967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289969⟩, True.intro⟩, True.intro⟩, step289970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199814 : Forces 13 101 12 [1,3,0,10,8,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step125892 : Forces 13 101 11 [1,3,0,10,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199812⟩, True.intro⟩, step199813⟩, step199814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199815 : Forces 13 101 12 [1,3,0,0,8,5,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199816 : Forces 13 101 12 [1,3,11,0,8,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step289971 : Forces 13 101 13 [1,3,0,11,8,5,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step289972 : Forces 13 101 13 [1,3,12,11,8,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step414358 : Forces 13 101 15 [1,3,0,11,8,5,10,6,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414359 : Forces 13 101 15 [1,3,14,11,8,5,10,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414360 : Forces 13 101 15 [1,3,0,11,8,5,10,6,12,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369425 : Forces 13 101 14 [1,3,0,11,8,5,10,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step414358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289973 : Forces 13 101 13 [1,3,0,11,8,5,10,6,12,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369425
  decide +kernel

theorem step289974 : Forces 13 101 13 [1,3,0,11,8,5,10,6,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199817 : Forces 13 101 12 [1,3,0,11,8,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step289971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289973⟩, step289974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289975 : Forces 13 101 13 [1,3,0,0,8,5,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289976 : Forces 13 101 13 [1,3,12,0,8,5,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step414361 : Forces 13 101 15 [1,3,0,12,8,5,10,6,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414362 : Forces 13 101 15 [1,3,14,12,8,5,10,6,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step414363 : Forces 13 101 15 [1,3,0,12,8,5,10,6,11,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369426 : Forces 13 101 14 [1,3,0,12,8,5,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step414361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289977 : Forces 13 101 13 [1,3,0,12,8,5,10,6,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369426
  decide +kernel

theorem step289978 : Forces 13 101 13 [1,3,0,0,8,5,10,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199818 : Forces 13 101 12 [1,3,0,0,8,5,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step289975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289976⟩, step289977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289979 : Forces 13 101 13 [1,3,0,0,8,5,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step289980 : Forces 13 101 13 [1,3,12,0,8,5,10,6,0,11,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step289981 : Forces 13 101 13 [1,3,0,12,8,5,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step289982 : Forces 13 101 13 [1,3,0,0,8,5,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199819 : Forces 13 101 12 [1,3,0,0,8,5,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step289979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289980⟩, step289981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125893 : Forces 13 101 11 [1,3,0,0,8,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199816⟩, step199817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199818⟩, step199819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199820 : Forces 13 101 12 [1,3,0,0,8,5,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step289983 : Forces 13 101 13 [1,3,11,0,8,5,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step289984 : Forces 13 101 13 [1,3,11,12,8,5,0,6,10,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step289985 : Forces 13 101 13 [1,3,11,0,8,5,12,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449639 : Forces 13 101 18 [1,3,11,0,8,5,0,6,10,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449640 : Forces 13 101 18 [1,3,11,17,8,5,0,6,10,12,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step449641 : Forces 13 101 18 [1,3,11,0,8,5,17,6,10,12,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step445956 : Forces 13 101 17 [1,3,11,0,8,5,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step449639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449640⟩, True.intro⟩, True.intro⟩, step449641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436500 : Forces 13 101 16 [1,3,11,0,8,5,0,6,10,12,7,2] [] Required := by
  refine advance 7 9 ?_ step445956
  decide +kernel

theorem step414364 : Forces 13 101 15 [1,3,11,0,8,5,0,6,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step436500
  decide +kernel

theorem step369427 : Forces 13 101 14 [1,3,11,0,8,5,0,6,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step414364
  decide +kernel

theorem step289986 : Forces 13 101 13 [1,3,11,0,8,5,0,6,10,12,7,2] [] Required := by
  refine advance 4 6 ?_ step369427
  decide +kernel

theorem step199821 : Forces 13 101 12 [1,3,11,0,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step289983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289984⟩, True.intro⟩, True.intro⟩, step289985⟩, True.intro⟩, True.intro⟩, step289986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289987 : Forces 13 101 13 [1,3,0,11,8,5,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289988 : Forces 13 101 13 [1,3,12,11,8,5,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step414365 : Forces 13 101 15 [1,3,0,11,8,5,12,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414366 : Forces 13 101 15 [1,3,14,11,8,5,12,6,10,0,7,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step414367 : Forces 13 101 15 [1,3,0,11,8,5,12,6,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step369428 : Forces 13 101 14 [1,3,0,11,8,5,12,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step414365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289989 : Forces 13 101 13 [1,3,0,11,8,5,12,6,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369428
  decide +kernel

theorem step289990 : Forces 13 101 13 [1,3,0,11,8,5,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step199822 : Forces 13 101 12 [1,3,0,11,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step289987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289989⟩, True.intro⟩, True.intro⟩, step289990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199823 : Forces 13 101 12 [1,3,0,0,8,5,11,6,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step289991 : Forces 13 101 13 [1,3,0,0,8,5,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step289992 : Forces 13 101 13 [1,3,12,0,8,5,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step289993 : Forces 13 101 13 [1,3,0,12,8,5,0,6,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step289994 : Forces 13 101 13 [1,3,0,0,8,5,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199824 : Forces 13 101 12 [1,3,0,0,8,5,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step289991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289992⟩, step289993⟩, True.intro⟩, True.intro⟩, step289994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125894 : Forces 13 101 11 [1,3,0,0,8,5,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step199820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199821⟩, step199822⟩, True.intro⟩, True.intro⟩, step199823⟩, True.intro⟩, True.intro⟩, step199824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199825 : Forces 13 101 12 [1,3,0,0,8,5,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step289995 : Forces 13 101 13 [1,3,11,0,8,5,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445957 : Forces 13 101 17 [1,3,11,12,8,5,0,6,0,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445958 : Forces 13 101 17 [1,3,11,12,8,5,16,6,0,10,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step445959 : Forces 13 101 17 [1,3,11,12,8,5,0,6,16,10,7,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step436501 : Forces 13 101 16 [1,3,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step445957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445958⟩, True.intro⟩, step445959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414368 : Forces 13 101 15 [1,3,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step436501
  decide +kernel

theorem step369429 : Forces 13 101 14 [1,3,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step414368
  decide +kernel

theorem step289996 : Forces 13 101 13 [1,3,11,12,8,5,0,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step369429
  decide +kernel

theorem step289997 : Forces 13 101 13 [1,3,11,0,8,5,12,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step289998 : Forces 13 101 13 [1,3,11,0,8,5,0,6,12,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step199826 : Forces 13 101 12 [1,3,11,0,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step289995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step289996⟩, True.intro⟩, True.intro⟩, step289997⟩, True.intro⟩, step289998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199827 : Forces 13 101 12 [1,3,0,11,8,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step199828 : Forces 13 101 12 [1,3,0,0,8,5,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step199829 : Forces 13 101 12 [1,3,0,0,8,5,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125895 : Forces 13 101 11 [1,3,0,0,8,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step199825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199826⟩, step199827⟩, True.intro⟩, True.intro⟩, step199828⟩, True.intro⟩, step199829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69042 : Forces 13 101 10 [1,3,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step125890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125891⟩, step125892⟩, True.intro⟩, True.intro⟩, step125893⟩, True.intro⟩, step125894⟩, step125895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32368 : Forces 13 101 9 [1,3,0,0,8,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69042
  decide +kernel

theorem step125896 : Forces 13 101 11 [1,3,0,0,0,5,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step125897 : Forces 13 101 11 [1,3,10,0,0,5,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step199830 : Forces 13 101 12 [1,3,0,10,0,5,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199831 : Forces 13 101 12 [1,3,11,10,0,5,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step289999 : Forces 13 101 13 [1,3,0,10,11,5,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290000 : Forces 13 101 13 [1,3,12,10,11,5,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290001 : Forces 13 101 13 [1,3,0,10,11,5,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290002 : Forces 13 101 13 [1,3,0,10,11,5,8,6,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step199832 : Forces 13 101 12 [1,3,0,10,11,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step289999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290001⟩, step290002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290003 : Forces 13 101 13 [1,3,0,10,0,5,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290004 : Forces 13 101 13 [1,3,12,10,0,5,8,6,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step290005 : Forces 13 101 13 [1,3,0,10,12,5,8,6,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290006 : Forces 13 101 13 [1,3,0,10,0,5,8,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step199833 : Forces 13 101 12 [1,3,0,10,0,5,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step290003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290004⟩, True.intro⟩, step290005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290007 : Forces 13 101 13 [1,3,0,10,0,5,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290008 : Forces 13 101 13 [1,3,12,10,0,5,8,6,0,11,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step436502 : Forces 13 101 16 [1,3,0,10,12,5,8,6,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436503 : Forces 13 101 16 [1,3,15,10,12,5,8,6,0,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436504 : Forces 13 101 16 [1,3,0,10,12,5,8,6,15,11,7,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step414369 : Forces 13 101 15 [1,3,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step436502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369430 : Forces 13 101 14 [1,3,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step414369
  decide +kernel

theorem step290009 : Forces 13 101 13 [1,3,0,10,12,5,8,6,0,11,7,2] [] Required := by
  refine advance 5 7 ?_ step369430
  decide +kernel

theorem step290010 : Forces 13 101 13 [1,3,0,10,0,5,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step199834 : Forces 13 101 12 [1,3,0,10,0,5,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step290007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290008⟩, True.intro⟩, step290009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125898 : Forces 13 101 11 [1,3,0,10,0,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199831⟩, True.intro⟩, step199832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199833⟩, step199834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199835 : Forces 13 101 12 [1,3,0,0,10,5,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step199836 : Forces 13 101 12 [1,3,11,0,10,5,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step290011 : Forces 13 101 13 [1,3,0,11,10,5,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step290012 : Forces 13 101 13 [1,3,12,11,10,5,8,6,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step290013 : Forces 13 101 13 [1,3,0,11,10,5,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290014 : Forces 13 101 13 [1,3,0,11,10,5,8,6,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step199837 : Forces 13 101 12 [1,3,0,11,10,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step290011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290013⟩, step290014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290015 : Forces 13 101 13 [1,3,0,0,10,5,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290016 : Forces 13 101 13 [1,3,12,0,10,5,8,6,11,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step445960 : Forces 13 101 17 [1,3,0,12,10,5,8,6,11,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step445961 : Forces 13 101 17 [1,3,16,12,10,5,8,6,11,0,7,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step445962 : Forces 13 101 17 [1,3,0,12,10,5,8,6,11,16,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step436505 : Forces 13 101 16 [1,3,0,12,10,5,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step445960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414370 : Forces 13 101 15 [1,3,0,12,10,5,8,6,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step436505
  decide +kernel

theorem step369431 : Forces 13 101 14 [1,3,0,12,10,5,8,6,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step414370
  decide +kernel

theorem step290017 : Forces 13 101 13 [1,3,0,12,10,5,8,6,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369431
  decide +kernel

theorem step290018 : Forces 13 101 13 [1,3,0,0,10,5,8,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step199838 : Forces 13 101 12 [1,3,0,0,10,5,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step290015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290016⟩, step290017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199839 : Forces 13 101 12 [1,3,0,0,10,5,8,6,0,11,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step125899 : Forces 13 101 11 [1,3,0,0,10,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step199835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199836⟩, step199837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199838⟩, step199839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199840 : Forces 13 101 12 [1,3,0,0,0,5,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step199841 : Forces 13 101 12 [1,3,11,0,0,5,8,6,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step290019 : Forces 13 101 13 [1,3,0,11,0,5,8,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290020 : Forces 13 101 13 [1,3,12,11,0,5,8,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step436506 : Forces 13 101 16 [1,3,0,11,12,5,8,6,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436507 : Forces 13 101 16 [1,3,15,11,12,5,8,6,10,0,7,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step436508 : Forces 13 101 16 [1,3,0,11,12,5,8,6,10,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step414371 : Forces 13 101 15 [1,3,0,11,12,5,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step436506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369432 : Forces 13 101 14 [1,3,0,11,12,5,8,6,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step414371
  decide +kernel

theorem step290021 : Forces 13 101 13 [1,3,0,11,12,5,8,6,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369432
  decide +kernel

theorem step290022 : Forces 13 101 13 [1,3,0,11,0,5,8,6,10,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step199842 : Forces 13 101 12 [1,3,0,11,0,5,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step290019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290020⟩, True.intro⟩, step290021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199843 : Forces 13 101 12 [1,3,0,0,11,5,8,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199844 : Forces 13 101 12 [1,3,0,0,0,5,8,6,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step125900 : Forces 13 101 11 [1,3,0,0,0,5,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step199840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199841⟩, step199842⟩, step199843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125901 : Forces 13 101 11 [1,3,0,0,0,5,8,6,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69043 : Forces 13 101 10 [1,3,0,0,0,5,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step125896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125897⟩, step125898⟩, step125899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125900⟩, step125901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32369 : Forces 13 101 9 [1,3,0,0,0,5,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69043
  decide +kernel

theorem step125902 : Forces 13 101 11 [1,3,0,0,0,5,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step125903 : Forces 13 101 11 [1,3,10,0,0,5,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step199845 : Forces 13 101 12 [1,3,0,10,0,5,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199846 : Forces 13 101 12 [1,3,11,10,0,5,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290023 : Forces 13 101 13 [1,3,0,10,11,5,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290024 : Forces 13 101 13 [1,3,12,10,11,5,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290025 : Forces 13 101 13 [1,3,0,10,11,5,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290026 : Forces 13 101 13 [1,3,0,10,11,5,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step199847 : Forces 13 101 12 [1,3,0,10,11,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step290023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290025⟩, True.intro⟩, True.intro⟩, step290026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290027 : Forces 13 101 13 [1,3,0,10,0,5,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290028 : Forces 13 101 13 [1,3,12,10,0,5,11,6,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step290029 : Forces 13 101 13 [1,3,0,10,12,5,11,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step290030 : Forces 13 101 13 [1,3,0,10,0,5,11,6,8,12,7,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step199848 : Forces 13 101 12 [1,3,0,10,0,5,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step290027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290028⟩, True.intro⟩, step290029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290031 : Forces 13 101 13 [1,3,0,10,0,5,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290032 : Forces 13 101 13 [1,3,12,10,0,5,0,6,8,11,7,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step369433 : Forces 13 101 14 [1,3,0,10,12,5,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369434 : Forces 13 101 14 [1,3,13,10,12,5,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step369435 : Forces 13 101 14 [1,3,0,10,12,5,13,6,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step290033 : Forces 13 101 13 [1,3,0,10,12,5,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step369433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290034 : Forces 13 101 13 [1,3,0,10,0,5,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199849 : Forces 13 101 12 [1,3,0,10,0,5,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step290031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290032⟩, True.intro⟩, step290033⟩, True.intro⟩, step290034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125904 : Forces 13 101 11 [1,3,0,10,0,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step199845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199846⟩, True.intro⟩, step199847⟩, True.intro⟩, step199848⟩, True.intro⟩, True.intro⟩, step199849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199850 : Forces 13 101 12 [1,3,0,0,10,5,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199851 : Forces 13 101 12 [1,3,11,0,10,5,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290035 : Forces 13 101 13 [1,3,0,11,10,5,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290036 : Forces 13 101 13 [1,3,12,11,10,5,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290037 : Forces 13 101 13 [1,3,0,11,10,5,12,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290038 : Forces 13 101 13 [1,3,0,11,10,5,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step199852 : Forces 13 101 12 [1,3,0,11,10,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step290035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290037⟩, True.intro⟩, True.intro⟩, step290038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290039 : Forces 13 101 13 [1,3,0,0,10,5,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290040 : Forces 13 101 13 [1,3,12,0,10,5,11,6,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290041 : Forces 13 101 13 [1,3,0,12,10,5,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step290042 : Forces 13 101 13 [1,3,0,0,10,5,11,6,8,12,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step199853 : Forces 13 101 12 [1,3,0,0,10,5,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step290039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290040⟩, step290041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290043 : Forces 13 101 13 [1,3,0,0,10,5,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290044 : Forces 13 101 13 [1,3,12,0,10,5,0,6,8,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369436 : Forces 13 101 14 [1,3,0,12,10,5,0,6,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369437 : Forces 13 101 14 [1,3,13,12,10,5,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step369438 : Forces 13 101 14 [1,3,0,12,10,5,13,6,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step290045 : Forces 13 101 13 [1,3,0,12,10,5,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step369436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290046 : Forces 13 101 13 [1,3,0,0,10,5,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step199854 : Forces 13 101 12 [1,3,0,0,10,5,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step290043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290044⟩, step290045⟩, True.intro⟩, True.intro⟩, step290046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125905 : Forces 13 101 11 [1,3,0,0,10,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step199850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199851⟩, step199852⟩, True.intro⟩, True.intro⟩, step199853⟩, True.intro⟩, True.intro⟩, step199854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199855 : Forces 13 101 12 [1,3,0,0,0,5,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step199856 : Forces 13 101 12 [1,3,11,0,0,5,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290047 : Forces 13 101 13 [1,3,0,11,0,5,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290048 : Forces 13 101 13 [1,3,12,11,0,5,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step369439 : Forces 13 101 14 [1,3,0,11,12,5,10,6,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369440 : Forces 13 101 14 [1,3,13,11,12,5,10,6,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step369441 : Forces 13 101 14 [1,3,0,11,12,5,10,6,8,13,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step290049 : Forces 13 101 13 [1,3,0,11,12,5,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step369439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290050 : Forces 13 101 13 [1,3,0,11,0,5,10,6,8,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step199857 : Forces 13 101 12 [1,3,0,11,0,5,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step290047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290048⟩, True.intro⟩, step290049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199858 : Forces 13 101 12 [1,3,0,0,11,5,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199859 : Forces 13 101 12 [1,3,0,0,0,5,10,6,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step125906 : Forces 13 101 11 [1,3,0,0,0,5,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step199855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199856⟩, step199857⟩, step199858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125907 : Forces 13 101 11 [1,3,0,0,0,5,0,6,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step69044 : Forces 13 101 10 [1,3,0,0,0,5,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step125902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125903⟩, step125904⟩, step125905⟩, True.intro⟩, step125906⟩, True.intro⟩, True.intro⟩, step125907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32370 : Forces 13 101 9 [1,3,0,0,0,5,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69044
  decide +kernel

theorem step125908 : Forces 13 101 11 [1,3,0,0,0,5,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step199860 : Forces 13 101 12 [1,3,10,0,0,5,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step199861 : Forces 13 101 12 [1,3,10,11,0,5,0,6,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step199862 : Forces 13 101 12 [1,3,10,0,11,5,0,6,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step199863 : Forces 13 101 12 [1,3,10,0,0,5,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step199864 : Forces 13 101 12 [1,3,10,0,0,5,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step125909 : Forces 13 101 11 [1,3,10,0,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step199860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199861⟩, step199862⟩, True.intro⟩, step199863⟩, True.intro⟩, step199864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199865 : Forces 13 101 12 [1,3,0,10,0,5,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199866 : Forces 13 101 12 [1,3,11,10,0,5,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step290051 : Forces 13 101 13 [1,3,0,10,11,5,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step290052 : Forces 13 101 13 [1,3,12,10,11,5,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290053 : Forces 13 101 13 [1,3,0,10,11,5,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step290054 : Forces 13 101 13 [1,3,0,10,11,5,0,6,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step199867 : Forces 13 101 12 [1,3,0,10,11,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step290051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290053⟩, True.intro⟩, step290054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199868 : Forces 13 101 12 [1,3,0,10,0,5,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step199869 : Forces 13 101 12 [1,3,0,10,0,5,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step125910 : Forces 13 101 11 [1,3,0,10,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step199865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199866⟩, True.intro⟩, step199867⟩, True.intro⟩, step199868⟩, True.intro⟩, step199869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125911 : Forces 13 101 11 [1,3,0,0,10,5,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step125912 : Forces 13 101 11 [1,3,0,0,0,5,10,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step125913 : Forces 13 101 11 [1,3,0,0,0,5,0,6,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step69045 : Forces 13 101 10 [1,3,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step125908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125909⟩, step125910⟩, step125911⟩, True.intro⟩, step125912⟩, True.intro⟩, step125913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32371 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69045
  decide +kernel

theorem step14482 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step32365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32366⟩, step32367⟩, step32368⟩, True.intro⟩, step32369⟩, True.intro⟩, step32370⟩, step32371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14483 : Forces 13 101 8 [1,3,0,0,0,5,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
