import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99448 : Forces 13 101 10 [3,5,0,0,0,1,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165591 : Forces 13 101 11 [3,5,9,0,0,1,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step252887 : Forces 13 101 12 [3,5,9,10,0,1,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252888 : Forces 13 101 12 [3,5,9,10,11,1,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step252889 : Forces 13 101 12 [3,5,9,10,0,1,11,7,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step348891 : Forces 13 101 13 [3,5,9,10,0,1,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348892 : Forces 13 101 13 [3,5,9,10,12,1,0,7,11,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348893 : Forces 13 101 13 [3,5,9,10,0,1,12,7,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step348894 : Forces 13 101 13 [3,5,9,10,0,1,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252890 : Forces 13 101 12 [3,5,9,10,0,1,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step348891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348892⟩, True.intro⟩, step348893⟩, True.intro⟩, True.intro⟩, step348894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252891 : Forces 13 101 12 [3,5,9,10,0,1,0,7,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step165592 : Forces 13 101 11 [3,5,9,10,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step252887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252888⟩, True.intro⟩, step252889⟩, True.intro⟩, step252890⟩, step252891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348895 : Forces 13 101 13 [3,5,9,0,10,1,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348896 : Forces 13 101 13 [3,5,9,12,10,1,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348897 : Forces 13 101 13 [3,5,9,0,10,1,12,7,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step403825 : Forces 13 101 14 [3,5,9,0,10,1,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403826 : Forces 13 101 14 [3,5,9,13,10,1,0,7,12,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403827 : Forces 13 101 14 [3,5,9,0,10,1,13,7,12,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step403828 : Forces 13 101 14 [3,5,9,0,10,1,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348898 : Forces 13 101 13 [3,5,9,0,10,1,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step403825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403826⟩, True.intro⟩, True.intro⟩, step403827⟩, True.intro⟩, True.intro⟩, step403828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348899 : Forces 13 101 13 [3,5,9,0,10,1,0,7,0,12,4,2] [] Required := by
  refine priced 10005 [(541,p 0x64c4a0992730839478c41862083102),(270,p 0x1525282241cc1ce51a2106),(1892,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step252892 : Forces 13 101 12 [3,5,9,0,10,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348896⟩, True.intro⟩, True.intro⟩, step348897⟩, True.intro⟩, step348898⟩, step348899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165593 : Forces 13 101 11 [3,5,9,0,10,1,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252892
  decide +kernel

theorem step165594 : Forces 13 101 11 [3,5,9,0,0,1,10,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step165595 : Forces 13 101 11 [3,5,9,0,0,1,0,7,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step165596 : Forces 13 101 11 [3,5,9,0,0,1,0,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step99449 : Forces 13 101 10 [3,5,9,0,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165592⟩, step165593⟩, True.intro⟩, step165594⟩, True.intro⟩, step165595⟩, step165596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165597 : Forces 13 101 11 [3,5,0,9,0,1,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252893 : Forces 13 101 12 [3,5,10,9,0,1,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252894 : Forces 13 101 12 [3,5,10,9,11,1,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step252895 : Forces 13 101 12 [3,5,10,9,0,1,11,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252896 : Forces 13 101 12 [3,5,10,9,0,1,0,7,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step252897 : Forces 13 101 12 [3,5,10,9,0,1,0,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165598 : Forces 13 101 11 [3,5,10,9,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step252893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252894⟩, True.intro⟩, step252895⟩, True.intro⟩, step252896⟩, step252897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165599 : Forces 13 101 11 [3,5,0,9,10,1,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834618820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step348900 : Forces 13 101 13 [3,5,0,9,0,1,10,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348901 : Forces 13 101 13 [3,5,12,9,0,1,10,7,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348902 : Forces 13 101 13 [3,5,0,9,12,1,10,7,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403829 : Forces 13 101 14 [3,5,0,9,0,1,10,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403830 : Forces 13 101 14 [3,5,13,9,0,1,10,7,12,0,4,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step403831 : Forces 13 101 14 [3,5,0,9,13,1,10,7,12,0,4,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step403832 : Forces 13 101 14 [3,5,0,9,0,1,10,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step348903 : Forces 13 101 13 [3,5,0,9,0,1,10,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step403829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403830⟩, True.intro⟩, step403831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348904 : Forces 13 101 13 [3,5,0,9,0,1,10,7,0,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step252898 : Forces 13 101 12 [3,5,0,9,0,1,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348901⟩, True.intro⟩, step348902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348903⟩, step348904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165600 : Forces 13 101 11 [3,5,0,9,0,1,10,7,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step252898
  decide +kernel

theorem step252899 : Forces 13 101 12 [3,5,0,9,0,1,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348905 : Forces 13 101 13 [3,5,11,9,0,1,0,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348906 : Forces 13 101 13 [3,5,11,9,12,1,0,7,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348907 : Forces 13 101 13 [3,5,11,9,0,1,12,7,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step348908 : Forces 13 101 13 [3,5,11,9,0,1,0,7,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252900 : Forces 13 101 12 [3,5,11,9,0,1,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step348905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348906⟩, True.intro⟩, step348907⟩, True.intro⟩, True.intro⟩, step348908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252901 : Forces 13 101 12 [3,5,0,9,11,1,0,7,10,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step403833 : Forces 13 101 14 [3,5,0,9,0,1,11,7,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step403834 : Forces 13 101 14 [3,5,13,9,0,1,11,7,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step403835 : Forces 13 101 14 [3,5,0,9,13,1,11,7,10,0,4,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step403836 : Forces 13 101 14 [3,5,0,9,0,1,11,7,10,13,4,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step348909 : Forces 13 101 13 [3,5,0,9,0,1,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step403833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403834⟩, True.intro⟩, step403835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252902 : Forces 13 101 12 [3,5,0,9,0,1,11,7,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step348909
  decide +kernel

theorem step252903 : Forces 13 101 12 [3,5,0,9,0,1,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step165601 : Forces 13 101 11 [3,5,0,9,0,1,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step252899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252900⟩, True.intro⟩, step252901⟩, True.intro⟩, step252902⟩, True.intro⟩, True.intro⟩, step252903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252904 : Forces 13 101 12 [3,5,0,9,0,1,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252905 : Forces 13 101 12 [3,5,11,9,0,1,0,7,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step403837 : Forces 13 101 14 [3,5,0,9,11,1,0,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403838 : Forces 13 101 14 [3,5,13,9,11,1,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step403839 : Forces 13 101 14 [3,5,0,9,11,1,13,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step403840 : Forces 13 101 14 [3,5,0,9,11,1,0,7,13,10,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step348910 : Forces 13 101 13 [3,5,0,9,11,1,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step403837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403839⟩, True.intro⟩, step403840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252906 : Forces 13 101 12 [3,5,0,9,11,1,0,7,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step348910
  decide +kernel

theorem step403841 : Forces 13 101 14 [3,5,0,9,0,1,11,7,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403842 : Forces 13 101 14 [3,5,13,9,0,1,11,7,0,10,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step403843 : Forces 13 101 14 [3,5,0,9,13,1,11,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403844 : Forces 13 101 14 [3,5,0,9,0,1,11,7,13,10,4,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step348911 : Forces 13 101 13 [3,5,0,9,0,1,11,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step403841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403842⟩, True.intro⟩, step403843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252907 : Forces 13 101 12 [3,5,0,9,0,1,11,7,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step348911
  decide +kernel

theorem step252908 : Forces 13 101 12 [3,5,0,9,0,1,0,7,11,10,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165602 : Forces 13 101 11 [3,5,0,9,0,1,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step252904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252905⟩, True.intro⟩, step252906⟩, True.intro⟩, step252907⟩, True.intro⟩, step252908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99450 : Forces 13 101 10 [3,5,0,9,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step165597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165598⟩, True.intro⟩, step165599⟩, True.intro⟩, step165600⟩, True.intro⟩, step165601⟩, step165602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252909 : Forces 13 101 12 [3,5,0,0,9,1,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348912 : Forces 13 101 13 [3,5,11,0,9,1,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348913 : Forces 13 101 13 [3,5,11,12,9,1,0,7,0,0,4,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step348914 : Forces 13 101 13 [3,5,11,0,9,1,12,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step348915 : Forces 13 101 13 [3,5,11,0,9,1,0,7,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step348916 : Forces 13 101 13 [3,5,11,0,9,1,0,7,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252910 : Forces 13 101 12 [3,5,11,0,9,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348913⟩, True.intro⟩, True.intro⟩, step348914⟩, True.intro⟩, step348915⟩, step348916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348917 : Forces 13 101 13 [3,5,0,11,9,1,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step348918 : Forces 13 101 13 [3,5,12,11,9,1,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step348919 : Forces 13 101 13 [3,5,0,11,9,1,12,7,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step348920 : Forces 13 101 13 [3,5,0,11,9,1,0,7,12,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step403845 : Forces 13 101 14 [3,5,0,11,9,1,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403846 : Forces 13 101 14 [3,5,13,11,9,1,0,7,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step403847 : Forces 13 101 14 [3,5,0,11,9,1,13,7,0,12,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step403848 : Forces 13 101 14 [3,5,0,11,9,1,0,7,13,12,4,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step348921 : Forces 13 101 13 [3,5,0,11,9,1,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step403845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403847⟩, True.intro⟩, step403848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252911 : Forces 13 101 12 [3,5,0,11,9,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step348917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348919⟩, True.intro⟩, step348920⟩, step348921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252912 : Forces 13 101 12 [3,5,0,0,9,1,11,7,0,0,4,2] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step348922 : Forces 13 101 13 [3,5,0,0,9,1,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403849 : Forces 13 101 14 [3,5,12,0,9,1,0,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403850 : Forces 13 101 14 [3,5,12,13,9,1,0,7,11,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403851 : Forces 13 101 14 [3,5,12,0,9,1,13,7,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step403852 : Forces 13 101 14 [3,5,12,0,9,1,0,7,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348923 : Forces 13 101 13 [3,5,12,0,9,1,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step403849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403850⟩, True.intro⟩, True.intro⟩, step403851⟩, True.intro⟩, True.intro⟩, step403852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403853 : Forces 13 101 14 [3,5,0,12,9,1,0,7,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step403854 : Forces 13 101 14 [3,5,13,12,9,1,0,7,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step403855 : Forces 13 101 14 [3,5,0,12,9,1,13,7,11,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step432083 : Forces 13 101 15 [3,5,0,12,9,1,0,7,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432084 : Forces 13 101 15 [3,5,14,12,9,1,0,7,11,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step432085 : Forces 13 101 15 [3,5,0,12,9,1,14,7,11,13,4,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step403856 : Forces 13 101 14 [3,5,0,12,9,1,0,7,11,13,4,2] [] Required := by
  refine splitGap ?_ step432083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348924 : Forces 13 101 13 [3,5,0,12,9,1,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step403853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403855⟩, True.intro⟩, True.intro⟩, step403856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348925 : Forces 13 101 13 [3,5,0,0,9,1,12,7,11,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x18a50d1c318818c2)] ?_
  decide +kernel

theorem step348926 : Forces 13 101 13 [3,5,0,0,9,1,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step252913 : Forces 13 101 12 [3,5,0,0,9,1,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step348922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348923⟩, step348924⟩, True.intro⟩, True.intro⟩, step348925⟩, True.intro⟩, True.intro⟩, step348926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348927 : Forces 13 101 13 [3,5,0,0,9,1,0,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348928 : Forces 13 101 13 [3,5,12,0,9,1,0,7,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403857 : Forces 13 101 14 [3,5,0,12,9,1,0,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403858 : Forces 13 101 14 [3,5,13,12,9,1,0,7,0,11,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step403859 : Forces 13 101 14 [3,5,0,12,9,1,13,7,0,11,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step432086 : Forces 13 101 15 [3,5,0,12,9,1,0,7,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432087 : Forces 13 101 15 [3,5,14,12,9,1,0,7,13,11,4,2] [] Required := by
  refine collision 2 5 7 11 35 ?_
  decide +kernel

theorem step432088 : Forces 13 101 15 [3,5,0,12,9,1,14,7,13,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step403860 : Forces 13 101 14 [3,5,0,12,9,1,0,7,13,11,4,2] [] Required := by
  refine splitGap ?_ step432086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348929 : Forces 13 101 13 [3,5,0,12,9,1,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step403857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403859⟩, True.intro⟩, step403860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348930 : Forces 13 101 13 [3,5,0,0,9,1,12,7,0,11,4,2] [] Required := by
  refine priced 5 [(1,p 0xa92940d1c318818c2),(1,p 0x4c94a058e18c4)] ?_
  decide +kernel

theorem step403861 : Forces 13 101 14 [3,5,0,0,9,1,0,7,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step432089 : Forces 13 101 15 [3,5,13,0,9,1,0,7,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step432090 : Forces 13 101 15 [3,5,13,14,9,1,0,7,12,11,4,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step432091 : Forces 13 101 15 [3,5,13,0,9,1,14,7,12,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step403862 : Forces 13 101 14 [3,5,13,0,9,1,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step432089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432090⟩, True.intro⟩, True.intro⟩, step432091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403863 : Forces 13 101 14 [3,5,0,13,9,1,0,7,12,11,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403864 : Forces 13 101 14 [3,5,0,0,9,1,13,7,12,11,4,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step348931 : Forces 13 101 13 [3,5,0,0,9,1,0,7,12,11,4,2] [] Required := by
  refine splitGap ?_ step403861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403862⟩, step403863⟩, True.intro⟩, True.intro⟩, step403864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252914 : Forces 13 101 12 [3,5,0,0,9,1,0,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step348927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348928⟩, step348929⟩, True.intro⟩, True.intro⟩, step348930⟩, True.intro⟩, step348931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165603 : Forces 13 101 11 [3,5,0,0,9,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step252909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252910⟩, step252911⟩, True.intro⟩, True.intro⟩, step252912⟩, True.intro⟩, step252913⟩, step252914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99451 : Forces 13 101 10 [3,5,0,0,9,1,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step165603
  decide +kernel

theorem step99452 : Forces 13 101 10 [3,5,0,0,0,1,9,7,0,0,4,2] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step165604 : Forces 13 101 11 [3,5,0,0,0,1,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step252915 : Forces 13 101 12 [3,5,10,0,0,1,0,7,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step348932 : Forces 13 101 13 [3,5,10,11,0,1,0,7,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348933 : Forces 13 101 13 [3,5,10,11,12,1,0,7,9,0,4,2] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520a94730939439c8),(667,p 0x64c52462904c939841ca),(333,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step348934 : Forces 13 101 13 [3,5,10,11,0,1,12,7,9,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step348935 : Forces 13 101 13 [3,5,10,11,0,1,0,7,9,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252916 : Forces 13 101 12 [3,5,10,11,0,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step348932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348933⟩, True.intro⟩, step348934⟩, True.intro⟩, True.intro⟩, step348935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403865 : Forces 13 101 14 [3,5,10,0,11,1,0,7,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403866 : Forces 13 101 14 [3,5,10,13,11,1,0,7,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403867 : Forces 13 101 14 [3,5,10,0,11,1,13,7,9,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step403868 : Forces 13 101 14 [3,5,10,0,11,1,0,7,9,13,4,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step348936 : Forces 13 101 13 [3,5,10,0,11,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step403865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403866⟩, True.intro⟩, True.intro⟩, step403867⟩, True.intro⟩, True.intro⟩, step403868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252917 : Forces 13 101 12 [3,5,10,0,11,1,0,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step348936
  decide +kernel

theorem step252918 : Forces 13 101 12 [3,5,10,0,0,1,11,7,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step252919 : Forces 13 101 12 [3,5,10,0,0,1,0,7,9,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165605 : Forces 13 101 11 [3,5,10,0,0,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step252915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252916⟩, step252917⟩, True.intro⟩, step252918⟩, True.intro⟩, True.intro⟩, step252919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252920 : Forces 13 101 12 [3,5,0,10,0,1,0,7,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252921 : Forces 13 101 12 [3,5,11,10,0,1,0,7,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step252922 : Forces 13 101 12 [3,5,0,10,11,1,0,7,9,0,4,2] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step252923 : Forces 13 101 12 [3,5,0,10,0,1,11,7,9,0,4,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252924 : Forces 13 101 12 [3,5,0,10,0,1,0,7,9,11,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165606 : Forces 13 101 11 [3,5,0,10,0,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step252920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252921⟩, True.intro⟩, step252922⟩, True.intro⟩, step252923⟩, True.intro⟩, True.intro⟩, step252924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348937 : Forces 13 101 13 [3,5,0,0,10,1,0,7,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step403869 : Forces 13 101 14 [3,5,12,0,10,1,0,7,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403870 : Forces 13 101 14 [3,5,12,13,10,1,0,7,9,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403871 : Forces 13 101 14 [3,5,12,0,10,1,13,7,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step403872 : Forces 13 101 14 [3,5,12,0,10,1,0,7,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step348938 : Forces 13 101 13 [3,5,12,0,10,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step403869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403870⟩, True.intro⟩, True.intro⟩, step403871⟩, True.intro⟩, True.intro⟩, step403872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348939 : Forces 13 101 13 [3,5,0,12,10,1,0,7,9,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730839439c834618830c2),(833,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step348940 : Forces 13 101 13 [3,5,0,0,10,1,12,7,9,0,4,2] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step348941 : Forces 13 101 13 [3,5,0,0,10,1,0,7,9,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step252925 : Forces 13 101 12 [3,5,0,0,10,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step348937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348938⟩, step348939⟩, True.intro⟩, True.intro⟩, step348940⟩, True.intro⟩, True.intro⟩, step348941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165607 : Forces 13 101 11 [3,5,0,0,10,1,0,7,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step252925
  decide +kernel

theorem step165608 : Forces 13 101 11 [3,5,0,0,0,1,10,7,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step165609 : Forces 13 101 11 [3,5,0,0,0,1,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step99453 : Forces 13 101 10 [3,5,0,0,0,1,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step165604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165605⟩, step165606⟩, step165607⟩, True.intro⟩, step165608⟩, True.intro⟩, True.intro⟩, step165609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165610 : Forces 13 101 11 [3,5,0,0,0,1,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165611 : Forces 13 101 11 [3,5,10,0,0,1,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step252926 : Forces 13 101 12 [3,5,0,10,0,1,0,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252927 : Forces 13 101 12 [3,5,11,10,0,1,0,7,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step432092 : Forces 13 101 15 [3,5,0,10,11,1,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432093 : Forces 13 101 15 [3,5,14,10,11,1,0,7,0,9,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step432094 : Forces 13 101 15 [3,5,0,10,11,1,14,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432095 : Forces 13 101 15 [3,5,0,10,11,1,0,7,14,9,4,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step403873 : Forces 13 101 14 [3,5,0,10,11,1,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step432092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432094⟩, True.intro⟩, step432095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348942 : Forces 13 101 13 [3,5,0,10,11,1,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step403873
  decide +kernel

theorem step252928 : Forces 13 101 12 [3,5,0,10,11,1,0,7,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step348942
  decide +kernel

theorem step252929 : Forces 13 101 12 [3,5,0,10,0,1,11,7,0,9,4,2] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step252930 : Forces 13 101 12 [3,5,0,10,0,1,0,7,11,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165612 : Forces 13 101 11 [3,5,0,10,0,1,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step252926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252927⟩, True.intro⟩, step252928⟩, True.intro⟩, step252929⟩, True.intro⟩, step252930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348943 : Forces 13 101 13 [3,5,0,0,10,1,0,7,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348944 : Forces 13 101 13 [3,5,12,0,10,1,0,7,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step432096 : Forces 13 101 15 [3,5,0,12,10,1,0,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432097 : Forces 13 101 15 [3,5,14,12,10,1,0,7,0,9,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step432098 : Forces 13 101 15 [3,5,0,12,10,1,14,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432099 : Forces 13 101 15 [3,5,0,12,10,1,0,7,14,9,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403874 : Forces 13 101 14 [3,5,0,12,10,1,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step432096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432098⟩, True.intro⟩, step432099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348945 : Forces 13 101 13 [3,5,0,12,10,1,0,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step403874
  decide +kernel

theorem step348946 : Forces 13 101 13 [3,5,0,0,10,1,12,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348947 : Forces 13 101 13 [3,5,0,0,10,1,0,7,12,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x890730d24318818c2)] ?_
  decide +kernel

theorem step252931 : Forces 13 101 12 [3,5,0,0,10,1,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step348943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348944⟩, step348945⟩, True.intro⟩, True.intro⟩, step348946⟩, True.intro⟩, step348947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165613 : Forces 13 101 11 [3,5,0,0,10,1,0,7,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step252931
  decide +kernel

theorem step165614 : Forces 13 101 11 [3,5,0,0,0,1,10,7,0,9,4,2] [] Required := by
  refine priced 9999 [(714,p 0xc98940949c4a4c44d24418820c2),(2857,p 0x25291a48e18c4),(2858,p 0x2108)] ?_
  decide +kernel

theorem step165615 : Forces 13 101 11 [3,5,0,0,0,1,0,7,10,9,4,2] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99454 : Forces 13 101 10 [3,5,0,0,0,1,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step165610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165611⟩, step165612⟩, step165613⟩, True.intro⟩, step165614⟩, True.intro⟩, step165615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48805 : Forces 13 101 9 [3,5,0,0,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step99448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99449⟩, step99450⟩, step99451⟩, True.intro⟩, step99452⟩, True.intro⟩, step99453⟩, step99454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21430 : Forces 13 101 8 [3,5,0,0,0,1,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48805
  decide +kernel

end Pure13L101
