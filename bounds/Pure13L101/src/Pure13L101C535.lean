import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62696 : Forces 13 101 10 [1,3,0,0,0,7,0,5,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115720 : Forces 13 101 11 [1,3,9,0,0,7,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step115721 : Forces 13 101 11 [1,3,9,10,0,7,0,5,0,0,2,6] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a0992731118a40c51852882942),(834,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step115722 : Forces 13 101 11 [1,3,9,0,10,7,0,5,0,0,2,6] [] Required := by
  refine priced 10004 [(455,p 0x1964c4a0992730839468c41862083102),(454,p 0xca64a5044839858841842082102),(2273,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step115723 : Forces 13 101 11 [1,3,9,0,0,7,10,5,0,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step115724 : Forces 13 101 11 [1,3,9,0,0,7,0,5,10,0,2,6] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step115725 : Forces 13 101 11 [1,3,9,0,0,7,0,5,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62697 : Forces 13 101 10 [1,3,9,0,0,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115721⟩, step115722⟩, True.intro⟩, step115723⟩, True.intro⟩, step115724⟩, step115725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115726 : Forces 13 101 11 [1,3,0,9,0,7,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115727 : Forces 13 101 11 [1,3,10,9,0,7,0,5,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step183862 : Forces 13 101 12 [1,3,0,9,10,7,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183863 : Forces 13 101 12 [1,3,11,9,10,7,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step271579 : Forces 13 101 13 [1,3,0,9,10,7,11,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271580 : Forces 13 101 13 [1,3,12,9,10,7,11,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step271581 : Forces 13 101 13 [1,3,0,9,10,7,11,5,12,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step359497 : Forces 13 101 14 [1,3,0,9,10,7,11,5,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359498 : Forces 13 101 14 [1,3,13,9,10,7,11,5,0,12,2,6] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step359499 : Forces 13 101 14 [1,3,0,9,10,7,11,5,13,12,2,6] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step271582 : Forces 13 101 13 [1,3,0,9,10,7,11,5,0,12,2,6] [] Required := by
  refine splitGap ?_ step359497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183864 : Forces 13 101 12 [1,3,0,9,10,7,11,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271581⟩, step271582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183865 : Forces 13 101 12 [1,3,0,9,10,7,0,5,11,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step183866 : Forces 13 101 12 [1,3,0,9,10,7,0,5,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115728 : Forces 13 101 11 [1,3,0,9,10,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183864⟩, True.intro⟩, step183865⟩, step183866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183867 : Forces 13 101 12 [1,3,0,9,0,7,10,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183868 : Forces 13 101 12 [1,3,11,9,0,7,10,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271583 : Forces 13 101 13 [1,3,0,9,11,7,10,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271584 : Forces 13 101 13 [1,3,12,9,11,7,10,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271585 : Forces 13 101 13 [1,3,0,9,11,7,10,5,12,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271586 : Forces 13 101 13 [1,3,0,9,11,7,10,5,0,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183869 : Forces 13 101 12 [1,3,0,9,11,7,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271585⟩, step271586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271587 : Forces 13 101 13 [1,3,0,9,0,7,10,5,11,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271588 : Forces 13 101 13 [1,3,12,9,0,7,10,5,11,0,2,6] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step271589 : Forces 13 101 13 [1,3,0,9,12,7,10,5,11,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271590 : Forces 13 101 13 [1,3,0,9,0,7,10,5,11,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183870 : Forces 13 101 12 [1,3,0,9,0,7,10,5,11,0,2,6] [] Required := by
  refine splitGap ?_ step271587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271588⟩, True.intro⟩, step271589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271591 : Forces 13 101 13 [1,3,0,9,0,7,10,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271592 : Forces 13 101 13 [1,3,12,9,0,7,10,5,0,11,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271593 : Forces 13 101 13 [1,3,0,9,12,7,10,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271594 : Forces 13 101 13 [1,3,0,9,0,7,10,5,12,11,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step183871 : Forces 13 101 12 [1,3,0,9,0,7,10,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271592⟩, True.intro⟩, step271593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115729 : Forces 13 101 11 [1,3,0,9,0,7,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183868⟩, True.intro⟩, step183869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183870⟩, step183871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183872 : Forces 13 101 12 [1,3,0,9,0,7,0,5,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183873 : Forces 13 101 12 [1,3,11,9,0,7,0,5,10,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step183874 : Forces 13 101 12 [1,3,0,9,11,7,0,5,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271595 : Forces 13 101 13 [1,3,0,9,0,7,11,5,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271596 : Forces 13 101 13 [1,3,12,9,0,7,11,5,10,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271597 : Forces 13 101 13 [1,3,0,9,12,7,11,5,10,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271598 : Forces 13 101 13 [1,3,0,9,0,7,11,5,10,12,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183875 : Forces 13 101 12 [1,3,0,9,0,7,11,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step271595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271596⟩, True.intro⟩, step271597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183876 : Forces 13 101 12 [1,3,0,9,0,7,0,5,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115730 : Forces 13 101 11 [1,3,0,9,0,7,0,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step183872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183873⟩, True.intro⟩, step183874⟩, True.intro⟩, step183875⟩, True.intro⟩, True.intro⟩, step183876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183877 : Forces 13 101 12 [1,3,0,9,0,7,0,5,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183878 : Forces 13 101 12 [1,3,11,9,0,7,0,5,0,10,2,6] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step183879 : Forces 13 101 12 [1,3,0,9,11,7,0,5,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step183880 : Forces 13 101 12 [1,3,0,9,0,7,11,5,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step183881 : Forces 13 101 12 [1,3,0,9,0,7,0,5,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115731 : Forces 13 101 11 [1,3,0,9,0,7,0,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step183877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183878⟩, True.intro⟩, step183879⟩, True.intro⟩, step183880⟩, True.intro⟩, step183881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62698 : Forces 13 101 10 [1,3,0,9,0,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115727⟩, True.intro⟩, step115728⟩, True.intro⟩, step115729⟩, True.intro⟩, step115730⟩, step115731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115732 : Forces 13 101 11 [1,3,0,0,9,7,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183882 : Forces 13 101 12 [1,3,10,0,9,7,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step183883 : Forces 13 101 12 [1,3,10,11,9,7,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step183884 : Forces 13 101 12 [1,3,10,0,9,7,11,5,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183885 : Forces 13 101 12 [1,3,10,0,9,7,0,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183886 : Forces 13 101 12 [1,3,10,0,9,7,0,5,0,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115733 : Forces 13 101 11 [1,3,10,0,9,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183883⟩, True.intro⟩, True.intro⟩, step183884⟩, True.intro⟩, step183885⟩, step183886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183887 : Forces 13 101 12 [1,3,0,10,9,7,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183888 : Forces 13 101 12 [1,3,11,10,9,7,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step183889 : Forces 13 101 12 [1,3,0,10,9,7,11,5,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183890 : Forces 13 101 12 [1,3,0,10,9,7,0,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183891 : Forces 13 101 12 [1,3,0,10,9,7,0,5,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115734 : Forces 13 101 11 [1,3,0,10,9,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183889⟩, True.intro⟩, step183890⟩, step183891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183892 : Forces 13 101 12 [1,3,0,0,9,7,10,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183893 : Forces 13 101 12 [1,3,11,0,9,7,10,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271599 : Forces 13 101 13 [1,3,0,11,9,7,10,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271600 : Forces 13 101 13 [1,3,12,11,9,7,10,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271601 : Forces 13 101 13 [1,3,0,11,9,7,10,5,12,0,2,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step271602 : Forces 13 101 13 [1,3,0,11,9,7,10,5,0,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step183894 : Forces 13 101 12 [1,3,0,11,9,7,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271601⟩, step271602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183895 : Forces 13 101 12 [1,3,0,0,9,7,10,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183896 : Forces 13 101 12 [1,3,0,0,9,7,10,5,0,11,2,6] [] Required := by
  refine priced 10004 [(417,p 0x64c4a0624e2d2612929134618830c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step115735 : Forces 13 101 11 [1,3,0,0,9,7,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183893⟩, step183894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183895⟩, step183896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183897 : Forces 13 101 12 [1,3,0,0,9,7,0,5,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183898 : Forces 13 101 12 [1,3,11,0,9,7,0,5,10,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step183899 : Forces 13 101 12 [1,3,0,11,9,7,0,5,10,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step183900 : Forces 13 101 12 [1,3,0,0,9,7,11,5,10,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183901 : Forces 13 101 12 [1,3,0,0,9,7,0,5,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115736 : Forces 13 101 11 [1,3,0,0,9,7,0,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step183897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183898⟩, step183899⟩, True.intro⟩, True.intro⟩, step183900⟩, True.intro⟩, True.intro⟩, step183901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183902 : Forces 13 101 12 [1,3,0,0,9,7,0,5,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183903 : Forces 13 101 12 [1,3,11,0,9,7,0,5,0,10,2,6] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step359500 : Forces 13 101 14 [1,3,0,11,9,7,0,5,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359501 : Forces 13 101 14 [1,3,13,11,9,7,0,5,0,10,2,6] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step359502 : Forces 13 101 14 [1,3,0,11,9,7,13,5,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step359503 : Forces 13 101 14 [1,3,0,11,9,7,0,5,13,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step271603 : Forces 13 101 13 [1,3,0,11,9,7,0,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step359500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359502⟩, True.intro⟩, step359503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183904 : Forces 13 101 12 [1,3,0,11,9,7,0,5,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step271603
  decide +kernel

theorem step183905 : Forces 13 101 12 [1,3,0,0,9,7,11,5,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step183906 : Forces 13 101 12 [1,3,0,0,9,7,0,5,11,10,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step115737 : Forces 13 101 11 [1,3,0,0,9,7,0,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step183902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183903⟩, step183904⟩, True.intro⟩, True.intro⟩, step183905⟩, True.intro⟩, step183906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62699 : Forces 13 101 10 [1,3,0,0,9,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115733⟩, step115734⟩, True.intro⟩, True.intro⟩, step115735⟩, True.intro⟩, step115736⟩, step115737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115738 : Forces 13 101 11 [1,3,0,0,0,7,9,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115739 : Forces 13 101 11 [1,3,10,0,0,7,9,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step183907 : Forces 13 101 12 [1,3,0,10,0,7,9,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183908 : Forces 13 101 12 [1,3,11,10,0,7,9,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183909 : Forces 13 101 12 [1,3,0,10,11,7,9,5,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183910 : Forces 13 101 12 [1,3,0,10,0,7,9,5,11,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step271604 : Forces 13 101 13 [1,3,0,10,0,7,9,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step271605 : Forces 13 101 13 [1,3,12,10,0,7,9,5,0,11,2,6] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step271606 : Forces 13 101 13 [1,3,0,10,12,7,9,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271607 : Forces 13 101 13 [1,3,0,10,0,7,9,5,12,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step183911 : Forces 13 101 12 [1,3,0,10,0,7,9,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271605⟩, True.intro⟩, step271606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115740 : Forces 13 101 11 [1,3,0,10,0,7,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183908⟩, True.intro⟩, step183909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183910⟩, step183911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183912 : Forces 13 101 12 [1,3,0,0,10,7,9,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183913 : Forces 13 101 12 [1,3,11,0,10,7,9,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183914 : Forces 13 101 12 [1,3,0,11,10,7,9,5,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183915 : Forces 13 101 12 [1,3,0,0,10,7,9,5,11,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183916 : Forces 13 101 12 [1,3,0,0,10,7,9,5,0,11,2,6] [] Required := by
  refine priced 10004 [(417,p 0x64c4a0624e2d2612929134618830c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step115741 : Forces 13 101 11 [1,3,0,0,10,7,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183913⟩, step183914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183915⟩, step183916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183917 : Forces 13 101 12 [1,3,0,0,0,7,9,5,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step183918 : Forces 13 101 12 [1,3,11,0,0,7,9,5,10,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step271608 : Forces 13 101 13 [1,3,0,11,0,7,9,5,10,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271609 : Forces 13 101 13 [1,3,12,11,0,7,9,5,10,0,2,6] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step271610 : Forces 13 101 13 [1,3,0,11,12,7,9,5,10,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271611 : Forces 13 101 13 [1,3,0,11,0,7,9,5,10,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183919 : Forces 13 101 12 [1,3,0,11,0,7,9,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step271608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271609⟩, True.intro⟩, step271610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183920 : Forces 13 101 12 [1,3,0,0,11,7,9,5,10,0,2,6] [] Required := by
  refine priced 10004 [(345,p 0x326292314816a39134618830c2),(460,p 0x326292314816a38f2c518828c2),(574,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step183921 : Forces 13 101 12 [1,3,0,0,0,7,9,5,10,11,2,6] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step115742 : Forces 13 101 11 [1,3,0,0,0,7,9,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step183917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183918⟩, step183919⟩, step183920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115743 : Forces 13 101 11 [1,3,0,0,0,7,9,5,0,10,2,6] [] Required := by
  refine priced 10003 [(667,p 0xc96940949c4a4c44d24418820c2),(2000,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step62700 : Forces 13 101 10 [1,3,0,0,0,7,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115739⟩, step115740⟩, step115741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115742⟩, step115743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115744 : Forces 13 101 11 [1,3,0,0,0,7,0,5,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115745 : Forces 13 101 11 [1,3,10,0,0,7,0,5,9,0,2,6] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step183922 : Forces 13 101 12 [1,3,0,10,0,7,0,5,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step183923 : Forces 13 101 12 [1,3,11,10,0,7,0,5,9,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step183924 : Forces 13 101 12 [1,3,0,10,11,7,0,5,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step271612 : Forces 13 101 13 [1,3,0,10,0,7,11,5,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step271613 : Forces 13 101 13 [1,3,12,10,0,7,11,5,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step271614 : Forces 13 101 13 [1,3,0,10,12,7,11,5,9,0,2,6] [] Required := by
  refine priced 10002 [(526,p 0xc98a48c5205a8e34618830c2),(527,p 0x64c5245a902c418820c2)] ?_
  decide +kernel

theorem step271615 : Forces 13 101 13 [1,3,0,10,0,7,11,5,9,12,2,6] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step183925 : Forces 13 101 12 [1,3,0,10,0,7,11,5,9,0,2,6] [] Required := by
  refine splitGap ?_ step271612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271613⟩, True.intro⟩, step271614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183926 : Forces 13 101 12 [1,3,0,10,0,7,0,5,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115746 : Forces 13 101 11 [1,3,0,10,0,7,0,5,9,0,2,6] [] Required := by
  refine splitGap ?_ step183922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183923⟩, True.intro⟩, step183924⟩, True.intro⟩, step183925⟩, True.intro⟩, True.intro⟩, step183926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183927 : Forces 13 101 12 [1,3,0,0,10,7,0,5,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183928 : Forces 13 101 12 [1,3,11,0,10,7,0,5,9,0,2,6] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step183929 : Forces 13 101 12 [1,3,0,11,10,7,0,5,9,0,2,6] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step183930 : Forces 13 101 12 [1,3,0,0,10,7,11,5,9,0,2,6] [] Required := by
  refine priced 9998 [(345,p 0x326292314816a39134618830c2),(689,p 0x19314916a40d2c418820c2),(345,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step183931 : Forces 13 101 12 [1,3,0,0,10,7,0,5,9,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115747 : Forces 13 101 11 [1,3,0,0,10,7,0,5,9,0,2,6] [] Required := by
  refine splitGap ?_ step183927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183928⟩, step183929⟩, True.intro⟩, True.intro⟩, step183930⟩, True.intro⟩, True.intro⟩, step183931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115748 : Forces 13 101 11 [1,3,0,0,0,7,10,5,9,0,2,6] [] Required := by
  refine priced 10003 [(182,p 0xc98a48c5205a8e4d134618830c2),(1000,p 0x64c5245a9044d2c418820c2),(273,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step115749 : Forces 13 101 11 [1,3,0,0,0,7,0,5,9,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62701 : Forces 13 101 10 [1,3,0,0,0,7,0,5,9,0,2,6] [] Required := by
  refine splitGap ?_ step115744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115745⟩, step115746⟩, step115747⟩, True.intro⟩, step115748⟩, True.intro⟩, True.intro⟩, step115749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115750 : Forces 13 101 11 [1,3,0,0,0,7,0,5,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step115751 : Forces 13 101 11 [1,3,10,0,0,7,0,5,0,9,2,6] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step271616 : Forces 13 101 13 [1,3,0,10,0,7,0,5,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step271617 : Forces 13 101 13 [1,3,12,10,0,7,0,5,0,9,2,6] [] Required := by
  refine priced 10001 [(1667,p 0xb94941120e61a3148),(833,p 0x992941120e61a3148)] ?_
  decide +kernel

theorem step359504 : Forces 13 101 14 [1,3,0,10,12,7,0,5,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359505 : Forces 13 101 14 [1,3,13,10,12,7,0,5,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409325 : Forces 13 101 15 [1,3,0,10,12,7,13,5,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409326 : Forces 13 101 15 [1,3,14,10,12,7,13,5,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409327 : Forces 13 101 15 [1,3,0,10,12,7,13,5,14,9,2,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step359506 : Forces 13 101 14 [1,3,0,10,12,7,13,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step409325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359507 : Forces 13 101 14 [1,3,0,10,12,7,0,5,13,9,2,6] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step271618 : Forces 13 101 13 [1,3,0,10,12,7,0,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step359504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359506⟩, True.intro⟩, step359507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271619 : Forces 13 101 13 [1,3,0,10,0,7,12,5,0,9,2,6] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step271620 : Forces 13 101 13 [1,3,0,10,0,7,0,5,12,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step183932 : Forces 13 101 12 [1,3,0,10,0,7,0,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step271616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271617⟩, True.intro⟩, step271618⟩, True.intro⟩, step271619⟩, True.intro⟩, step271620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115752 : Forces 13 101 11 [1,3,0,10,0,7,0,5,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183932
  decide +kernel

theorem step115753 : Forces 13 101 11 [1,3,0,0,10,7,0,5,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step115754 : Forces 13 101 11 [1,3,0,0,0,7,10,5,0,9,2,6] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step115755 : Forces 13 101 11 [1,3,0,0,0,7,0,5,10,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62702 : Forces 13 101 10 [1,3,0,0,0,7,0,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step115750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115751⟩, step115752⟩, step115753⟩, True.intro⟩, step115754⟩, True.intro⟩, step115755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29466 : Forces 13 101 9 [1,3,0,0,0,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step62696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62697⟩, step62698⟩, step62699⟩, True.intro⟩, step62700⟩, True.intro⟩, step62701⟩, step62702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13568 : Forces 13 101 8 [1,3,0,0,0,7,0,5,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29466
  decide +kernel

end Pure13L101
