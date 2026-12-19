import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36760 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137847 : Forces 13 101 11 [1,4,8,0,0,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step137848 : Forces 13 101 11 [1,4,8,10,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step137849 : Forces 13 101 11 [1,4,8,0,10,3,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step137850 : Forces 13 101 11 [1,4,8,0,0,3,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step214685 : Forces 13 101 12 [1,4,8,0,0,3,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419802 : Forces 13 101 15 [1,4,8,11,0,3,0,6,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439173 : Forces 13 101 16 [1,4,8,11,14,3,0,6,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439174 : Forces 13 101 16 [1,4,8,11,14,3,15,6,10,0,7,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step439175 : Forces 13 101 16 [1,4,8,11,14,3,0,6,10,15,7,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step419803 : Forces 13 101 15 [1,4,8,11,14,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step439173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439174⟩, True.intro⟩, True.intro⟩, step439175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419804 : Forces 13 101 15 [1,4,8,11,0,3,14,6,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step419805 : Forces 13 101 15 [1,4,8,11,0,3,0,6,10,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step379776 : Forces 13 101 14 [1,4,8,11,0,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step419802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419803⟩, True.intro⟩, step419804⟩, True.intro⟩, True.intro⟩, step419805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307273 : Forces 13 101 13 [1,4,8,11,0,3,0,6,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step379776
  decide +kernel

theorem step214686 : Forces 13 101 12 [1,4,8,11,0,3,0,6,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step307273
  decide +kernel

theorem step214687 : Forces 13 101 12 [1,4,8,0,11,3,0,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step214688 : Forces 13 101 12 [1,4,8,0,0,3,11,6,10,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step419806 : Forces 13 101 15 [1,4,8,0,0,3,0,6,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step419807 : Forces 13 101 15 [1,4,8,14,0,3,0,6,10,11,7,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step439176 : Forces 13 101 16 [1,4,8,0,14,3,0,6,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439177 : Forces 13 101 16 [1,4,8,15,14,3,0,6,10,11,7,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step439178 : Forces 13 101 16 [1,4,8,0,14,3,15,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step419808 : Forces 13 101 15 [1,4,8,0,14,3,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step439176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439177⟩, True.intro⟩, True.intro⟩, step439178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419809 : Forces 13 101 15 [1,4,8,0,0,3,14,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step379777 : Forces 13 101 14 [1,4,8,0,0,3,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step419806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419807⟩, step419808⟩, True.intro⟩, step419809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307274 : Forces 13 101 13 [1,4,8,0,0,3,0,6,10,11,7,2] [] Required := by
  refine advance 0 3 ?_ step379777
  decide +kernel

theorem step214689 : Forces 13 101 12 [1,4,8,0,0,3,0,6,10,11,7,2] [] Required := by
  refine advance 1 3 ?_ step307274
  decide +kernel

theorem step137851 : Forces 13 101 11 [1,4,8,0,0,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step214685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214686⟩, step214687⟩, True.intro⟩, step214688⟩, True.intro⟩, True.intro⟩, step214689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214690 : Forces 13 101 12 [1,4,8,0,0,3,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step214691 : Forces 13 101 12 [1,4,8,11,0,3,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step214692 : Forces 13 101 12 [1,4,8,0,11,3,0,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step214693 : Forces 13 101 12 [1,4,8,0,0,3,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step214694 : Forces 13 101 12 [1,4,8,0,0,3,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step137852 : Forces 13 101 11 [1,4,8,0,0,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step214690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214691⟩, step214692⟩, True.intro⟩, step214693⟩, True.intro⟩, step214694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77595 : Forces 13 101 10 [1,4,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step137847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137848⟩, step137849⟩, True.intro⟩, step137850⟩, True.intro⟩, step137851⟩, step137852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36761 : Forces 13 101 9 [1,4,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77595
  decide +kernel

theorem step137853 : Forces 13 101 11 [1,4,0,8,0,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137854 : Forces 13 101 11 [1,4,10,8,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step214695 : Forces 13 101 12 [1,4,0,8,10,3,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step214696 : Forces 13 101 12 [1,4,11,8,10,3,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step307275 : Forces 13 101 13 [1,4,0,8,10,3,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step307276 : Forces 13 101 13 [1,4,12,8,10,3,11,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step307277 : Forces 13 101 13 [1,4,0,8,10,3,11,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307278 : Forces 13 101 13 [1,4,0,8,10,3,11,6,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214697 : Forces 13 101 12 [1,4,0,8,10,3,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step307275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307277⟩, step307278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307279 : Forces 13 101 13 [1,4,0,8,10,3,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307280 : Forces 13 101 13 [1,4,12,8,10,3,0,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step307281 : Forces 13 101 13 [1,4,0,8,10,3,12,6,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step307282 : Forces 13 101 13 [1,4,0,8,10,3,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214698 : Forces 13 101 12 [1,4,0,8,10,3,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step307279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307281⟩, True.intro⟩, True.intro⟩, step307282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214699 : Forces 13 101 12 [1,4,0,8,10,3,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step137855 : Forces 13 101 11 [1,4,0,8,10,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step214695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214697⟩, True.intro⟩, step214698⟩, step214699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214700 : Forces 13 101 12 [1,4,0,8,0,3,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step214701 : Forces 13 101 12 [1,4,11,8,0,3,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214702 : Forces 13 101 12 [1,4,0,8,11,3,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step307283 : Forces 13 101 13 [1,4,0,8,0,3,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307284 : Forces 13 101 13 [1,4,12,8,0,3,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step307285 : Forces 13 101 13 [1,4,0,8,12,3,10,6,11,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step307286 : Forces 13 101 13 [1,4,0,8,0,3,10,6,11,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step214703 : Forces 13 101 12 [1,4,0,8,0,3,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step307283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307284⟩, True.intro⟩, step307285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307287 : Forces 13 101 13 [1,4,0,8,0,3,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307288 : Forces 13 101 13 [1,4,12,8,0,3,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step307289 : Forces 13 101 13 [1,4,0,8,12,3,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step307290 : Forces 13 101 13 [1,4,0,8,0,3,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step214704 : Forces 13 101 12 [1,4,0,8,0,3,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step307287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307288⟩, True.intro⟩, step307289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137856 : Forces 13 101 11 [1,4,0,8,0,3,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step214700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214701⟩, True.intro⟩, step214702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214703⟩, step214704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214705 : Forces 13 101 12 [1,4,0,8,0,3,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214706 : Forces 13 101 12 [1,4,11,8,0,3,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step307291 : Forces 13 101 13 [1,4,0,8,11,3,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307292 : Forces 13 101 13 [1,4,12,8,11,3,0,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step307293 : Forces 13 101 13 [1,4,0,8,11,3,12,6,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step307294 : Forces 13 101 13 [1,4,0,8,11,3,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step214707 : Forces 13 101 12 [1,4,0,8,11,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step307291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307293⟩, True.intro⟩, True.intro⟩, step307294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307295 : Forces 13 101 13 [1,4,0,8,0,3,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307296 : Forces 13 101 13 [1,4,12,8,0,3,11,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step307297 : Forces 13 101 13 [1,4,0,8,12,3,11,6,10,0,7,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step307298 : Forces 13 101 13 [1,4,0,8,0,3,11,6,10,12,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step214708 : Forces 13 101 12 [1,4,0,8,0,3,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step307295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307296⟩, True.intro⟩, step307297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307299 : Forces 13 101 13 [1,4,0,8,0,3,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307300 : Forces 13 101 13 [1,4,12,8,0,3,0,6,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step307301 : Forces 13 101 13 [1,4,0,8,12,3,0,6,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step307302 : Forces 13 101 13 [1,4,0,8,0,3,12,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step214709 : Forces 13 101 12 [1,4,0,8,0,3,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step307299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307300⟩, True.intro⟩, step307301⟩, True.intro⟩, step307302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137857 : Forces 13 101 11 [1,4,0,8,0,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step214705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214706⟩, True.intro⟩, step214707⟩, True.intro⟩, step214708⟩, True.intro⟩, True.intro⟩, step214709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214710 : Forces 13 101 12 [1,4,0,8,0,3,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214711 : Forces 13 101 12 [1,4,11,8,0,3,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step214712 : Forces 13 101 12 [1,4,0,8,11,3,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step214713 : Forces 13 101 12 [1,4,0,8,0,3,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step214714 : Forces 13 101 12 [1,4,0,8,0,3,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step137858 : Forces 13 101 11 [1,4,0,8,0,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step214710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214711⟩, True.intro⟩, step214712⟩, True.intro⟩, step214713⟩, True.intro⟩, step214714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77596 : Forces 13 101 10 [1,4,0,8,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step137853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137854⟩, True.intro⟩, step137855⟩, True.intro⟩, step137856⟩, True.intro⟩, step137857⟩, step137858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36762 : Forces 13 101 9 [1,4,0,8,0,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77596
  decide +kernel

theorem step137859 : Forces 13 101 11 [1,4,0,0,8,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307303 : Forces 13 101 13 [1,4,10,0,8,3,0,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step307304 : Forces 13 101 13 [1,4,10,12,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step307305 : Forces 13 101 13 [1,4,10,0,8,3,12,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step379778 : Forces 13 101 14 [1,4,10,0,8,3,0,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379779 : Forces 13 101 14 [1,4,10,13,8,3,0,6,12,0,7,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step379780 : Forces 13 101 14 [1,4,10,0,8,3,13,6,12,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447048 : Forces 13 101 17 [1,4,10,0,8,3,0,6,12,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447049 : Forces 13 101 17 [1,4,10,16,8,3,0,6,12,13,7,2] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step447050 : Forces 13 101 17 [1,4,10,0,8,3,16,6,12,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step439179 : Forces 13 101 16 [1,4,10,0,8,3,0,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step447048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447049⟩, True.intro⟩, True.intro⟩, step447050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419810 : Forces 13 101 15 [1,4,10,0,8,3,0,6,12,13,7,2] [] Required := by
  refine advance 0 3 ?_ step439179
  decide +kernel

theorem step379781 : Forces 13 101 14 [1,4,10,0,8,3,0,6,12,13,7,2] [] Required := by
  refine advance 1 3 ?_ step419810
  decide +kernel

theorem step307306 : Forces 13 101 13 [1,4,10,0,8,3,0,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step379778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379779⟩, True.intro⟩, True.intro⟩, step379780⟩, True.intro⟩, True.intro⟩, step379781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379782 : Forces 13 101 14 [1,4,10,0,8,3,0,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379783 : Forces 13 101 14 [1,4,10,13,8,3,0,6,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step379784 : Forces 13 101 14 [1,4,10,0,8,3,13,6,0,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step379785 : Forces 13 101 14 [1,4,10,0,8,3,0,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307307 : Forces 13 101 13 [1,4,10,0,8,3,0,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step379782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379783⟩, True.intro⟩, True.intro⟩, step379784⟩, True.intro⟩, step379785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214715 : Forces 13 101 12 [1,4,10,0,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step307303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307304⟩, True.intro⟩, True.intro⟩, step307305⟩, True.intro⟩, step307306⟩, step307307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137860 : Forces 13 101 11 [1,4,10,0,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214715
  decide +kernel

theorem step307308 : Forces 13 101 13 [1,4,0,10,8,3,0,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307309 : Forces 13 101 13 [1,4,12,10,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step307310 : Forces 13 101 13 [1,4,0,10,8,3,12,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step307311 : Forces 13 101 13 [1,4,0,10,8,3,0,6,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step307312 : Forces 13 101 13 [1,4,0,10,8,3,0,6,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step214716 : Forces 13 101 12 [1,4,0,10,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step307308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307310⟩, True.intro⟩, step307311⟩, step307312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137861 : Forces 13 101 11 [1,4,0,10,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214716
  decide +kernel

theorem step137862 : Forces 13 101 11 [1,4,0,0,8,3,10,6,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step307313 : Forces 13 101 13 [1,4,0,0,8,3,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step307314 : Forces 13 101 13 [1,4,12,0,8,3,0,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step379786 : Forces 13 101 14 [1,4,0,12,8,3,0,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step379787 : Forces 13 101 14 [1,4,13,12,8,3,0,6,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step379788 : Forces 13 101 14 [1,4,0,12,8,3,13,6,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step379789 : Forces 13 101 14 [1,4,0,12,8,3,0,6,10,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step307315 : Forces 13 101 13 [1,4,0,12,8,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step379786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379788⟩, True.intro⟩, True.intro⟩, step379789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379790 : Forces 13 101 14 [1,4,0,0,8,3,12,6,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379791 : Forces 13 101 14 [1,4,13,0,8,3,12,6,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step379792 : Forces 13 101 14 [1,4,0,13,8,3,12,6,10,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step379793 : Forces 13 101 14 [1,4,0,0,8,3,12,6,10,13,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step307316 : Forces 13 101 13 [1,4,0,0,8,3,12,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step379790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379791⟩, step379792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379794 : Forces 13 101 14 [1,4,0,0,8,3,0,6,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step419811 : Forces 13 101 15 [1,4,13,0,8,3,0,6,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419812 : Forces 13 101 15 [1,4,13,14,8,3,0,6,10,12,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step419813 : Forces 13 101 15 [1,4,13,0,8,3,14,6,10,12,7,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step379795 : Forces 13 101 14 [1,4,13,0,8,3,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step419811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419812⟩, True.intro⟩, True.intro⟩, step419813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379796 : Forces 13 101 14 [1,4,0,13,8,3,0,6,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step379797 : Forces 13 101 14 [1,4,0,0,8,3,13,6,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307317 : Forces 13 101 13 [1,4,0,0,8,3,0,6,10,12,7,2] [] Required := by
  refine splitGap ?_ step379794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379795⟩, step379796⟩, True.intro⟩, True.intro⟩, step379797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214717 : Forces 13 101 12 [1,4,0,0,8,3,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step307313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307314⟩, step307315⟩, True.intro⟩, True.intro⟩, step307316⟩, True.intro⟩, True.intro⟩, step307317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137863 : Forces 13 101 11 [1,4,0,0,8,3,0,6,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step214717
  decide +kernel

theorem step307318 : Forces 13 101 13 [1,4,0,0,8,3,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307319 : Forces 13 101 13 [1,4,12,0,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step379798 : Forces 13 101 14 [1,4,0,12,8,3,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step379799 : Forces 13 101 14 [1,4,13,12,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step379800 : Forces 13 101 14 [1,4,0,12,8,3,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step379801 : Forces 13 101 14 [1,4,0,12,8,3,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step307320 : Forces 13 101 13 [1,4,0,12,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step379798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379800⟩, True.intro⟩, step379801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307321 : Forces 13 101 13 [1,4,0,0,8,3,12,6,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step379802 : Forces 13 101 14 [1,4,0,0,8,3,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379803 : Forces 13 101 14 [1,4,13,0,8,3,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step419814 : Forces 13 101 15 [1,4,0,13,8,3,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419815 : Forces 13 101 15 [1,4,14,13,8,3,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419816 : Forces 13 101 15 [1,4,0,13,8,3,14,6,12,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step379804 : Forces 13 101 14 [1,4,0,13,8,3,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step419814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379805 : Forces 13 101 14 [1,4,0,0,8,3,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step307322 : Forces 13 101 13 [1,4,0,0,8,3,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step379802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379803⟩, step379804⟩, True.intro⟩, True.intro⟩, step379805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214718 : Forces 13 101 12 [1,4,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step307318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307319⟩, step307320⟩, True.intro⟩, True.intro⟩, step307321⟩, True.intro⟩, step307322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137864 : Forces 13 101 11 [1,4,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step214718
  decide +kernel

theorem step77597 : Forces 13 101 10 [1,4,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step137859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137860⟩, step137861⟩, True.intro⟩, True.intro⟩, step137862⟩, True.intro⟩, step137863⟩, step137864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36763 : Forces 13 101 9 [1,4,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77597
  decide +kernel

theorem step137865 : Forces 13 101 11 [1,4,0,0,0,3,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step137866 : Forces 13 101 11 [1,4,10,0,0,3,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step307323 : Forces 13 101 13 [1,4,0,10,0,3,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step307324 : Forces 13 101 13 [1,4,12,10,0,3,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step379806 : Forces 13 101 14 [1,4,0,10,12,3,8,6,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step379807 : Forces 13 101 14 [1,4,13,10,12,3,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step379808 : Forces 13 101 14 [1,4,0,10,12,3,8,6,13,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step379809 : Forces 13 101 14 [1,4,0,10,12,3,8,6,0,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step307325 : Forces 13 101 13 [1,4,0,10,12,3,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step379806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379808⟩, step379809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379810 : Forces 13 101 14 [1,4,0,10,0,3,8,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379811 : Forces 13 101 14 [1,4,13,10,0,3,8,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379812 : Forces 13 101 14 [1,4,0,10,13,3,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step379813 : Forces 13 101 14 [1,4,0,10,0,3,8,6,12,13,7,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step307326 : Forces 13 101 13 [1,4,0,10,0,3,8,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step379810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379811⟩, True.intro⟩, step379812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379814 : Forces 13 101 14 [1,4,0,10,0,3,8,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379815 : Forces 13 101 14 [1,4,13,10,0,3,8,6,0,12,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step439180 : Forces 13 101 16 [1,4,0,10,13,3,8,6,0,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439181 : Forces 13 101 16 [1,4,15,10,13,3,8,6,0,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step439182 : Forces 13 101 16 [1,4,0,10,13,3,8,6,15,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step419817 : Forces 13 101 15 [1,4,0,10,13,3,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step439180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379816 : Forces 13 101 14 [1,4,0,10,13,3,8,6,0,12,7,2] [] Required := by
  refine advance 6 8 ?_ step419817
  decide +kernel

theorem step379817 : Forces 13 101 14 [1,4,0,10,0,3,8,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307327 : Forces 13 101 13 [1,4,0,10,0,3,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step379814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379815⟩, True.intro⟩, step379816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214719 : Forces 13 101 12 [1,4,0,10,0,3,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step307323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307324⟩, True.intro⟩, step307325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307326⟩, step307327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137867 : Forces 13 101 11 [1,4,0,10,0,3,8,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step214719
  decide +kernel

theorem step137868 : Forces 13 101 11 [1,4,0,0,10,3,8,6,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step137869 : Forces 13 101 11 [1,4,0,0,0,3,8,6,10,0,7,2] [] Required := by
  refine priced 9997 [(217,p 0x19314918a40c51c628c4d13c618830c2),(870,p 0x64c524529044d24418820c2),(652,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step137870 : Forces 13 101 11 [1,4,0,0,0,3,8,6,0,10,7,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step77598 : Forces 13 101 10 [1,4,0,0,0,3,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step137865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137866⟩, step137867⟩, step137868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137869⟩, step137870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36764 : Forces 13 101 9 [1,4,0,0,0,3,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77598
  decide +kernel

theorem step137871 : Forces 13 101 11 [1,4,0,0,0,3,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137872 : Forces 13 101 11 [1,4,10,0,0,3,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step214720 : Forces 13 101 12 [1,4,0,10,0,3,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307328 : Forces 13 101 13 [1,4,11,10,0,3,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307329 : Forces 13 101 13 [1,4,11,10,12,3,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307330 : Forces 13 101 13 [1,4,11,10,0,3,12,6,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step307331 : Forces 13 101 13 [1,4,11,10,0,3,0,6,8,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step214721 : Forces 13 101 12 [1,4,11,10,0,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step307328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307329⟩, True.intro⟩, step307330⟩, True.intro⟩, True.intro⟩, step307331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214722 : Forces 13 101 12 [1,4,0,10,11,3,0,6,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214723 : Forces 13 101 12 [1,4,0,10,0,3,11,6,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step307332 : Forces 13 101 13 [1,4,0,10,0,3,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307333 : Forces 13 101 13 [1,4,12,10,0,3,0,6,8,11,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step307334 : Forces 13 101 13 [1,4,0,10,12,3,0,6,8,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step307335 : Forces 13 101 13 [1,4,0,10,0,3,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step214724 : Forces 13 101 12 [1,4,0,10,0,3,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step307332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307333⟩, True.intro⟩, step307334⟩, True.intro⟩, step307335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137873 : Forces 13 101 11 [1,4,0,10,0,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step214720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214721⟩, True.intro⟩, step214722⟩, True.intro⟩, step214723⟩, True.intro⟩, True.intro⟩, step214724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214725 : Forces 13 101 12 [1,4,0,0,10,3,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step307336 : Forces 13 101 13 [1,4,11,0,10,3,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step307337 : Forces 13 101 13 [1,4,11,12,10,3,0,6,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307338 : Forces 13 101 13 [1,4,11,0,10,3,12,6,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step449973 : Forces 13 101 18 [1,4,11,0,10,3,0,6,8,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449974 : Forces 13 101 18 [1,4,11,17,10,3,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 8 11 27 ?_
  decide +kernel

theorem step449975 : Forces 13 101 18 [1,4,11,0,10,3,17,6,8,12,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step447051 : Forces 13 101 17 [1,4,11,0,10,3,0,6,8,12,7,2] [] Required := by
  refine splitGap ?_ step449973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449974⟩, True.intro⟩, True.intro⟩, step449975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439183 : Forces 13 101 16 [1,4,11,0,10,3,0,6,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step447051
  decide +kernel

theorem step419818 : Forces 13 101 15 [1,4,11,0,10,3,0,6,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step439183
  decide +kernel

theorem step379818 : Forces 13 101 14 [1,4,11,0,10,3,0,6,8,12,7,2] [] Required := by
  refine advance 7 9 ?_ step419818
  decide +kernel

theorem step307339 : Forces 13 101 13 [1,4,11,0,10,3,0,6,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step379818
  decide +kernel

theorem step214726 : Forces 13 101 12 [1,4,11,0,10,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step307336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307337⟩, True.intro⟩, True.intro⟩, step307338⟩, True.intro⟩, True.intro⟩, step307339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307340 : Forces 13 101 13 [1,4,0,11,10,3,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307341 : Forces 13 101 13 [1,4,12,11,10,3,0,6,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307342 : Forces 13 101 13 [1,4,0,11,10,3,12,6,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step307343 : Forces 13 101 13 [1,4,0,11,10,3,0,6,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step214727 : Forces 13 101 12 [1,4,0,11,10,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step307340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307342⟩, True.intro⟩, True.intro⟩, step307343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214728 : Forces 13 101 12 [1,4,0,0,10,3,11,6,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step307344 : Forces 13 101 13 [1,4,0,0,10,3,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step439184 : Forces 13 101 16 [1,4,12,0,10,3,0,6,8,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439185 : Forces 13 101 16 [1,4,12,15,10,3,0,6,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step439186 : Forces 13 101 16 [1,4,12,0,10,3,15,6,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step419819 : Forces 13 101 15 [1,4,12,0,10,3,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step439184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439185⟩, True.intro⟩, True.intro⟩, step439186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379819 : Forces 13 101 14 [1,4,12,0,10,3,0,6,8,11,7,2] [] Required := by
  refine advance 7 9 ?_ step419819
  decide +kernel

theorem step307345 : Forces 13 101 13 [1,4,12,0,10,3,0,6,8,11,7,2] [] Required := by
  refine advance 4 6 ?_ step379819
  decide +kernel

theorem step307346 : Forces 13 101 13 [1,4,0,12,10,3,0,6,8,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step307347 : Forces 13 101 13 [1,4,0,0,10,3,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step214729 : Forces 13 101 12 [1,4,0,0,10,3,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step307344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307345⟩, step307346⟩, True.intro⟩, True.intro⟩, step307347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137874 : Forces 13 101 11 [1,4,0,0,10,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step214725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214726⟩, step214727⟩, True.intro⟩, True.intro⟩, step214728⟩, True.intro⟩, True.intro⟩, step214729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214730 : Forces 13 101 12 [1,4,0,0,0,3,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step214731 : Forces 13 101 12 [1,4,11,0,0,3,10,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step307348 : Forces 13 101 13 [1,4,0,11,0,3,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307349 : Forces 13 101 13 [1,4,12,11,0,3,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step307350 : Forces 13 101 13 [1,4,0,11,12,3,10,6,8,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step307351 : Forces 13 101 13 [1,4,0,11,0,3,10,6,8,12,7,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step214732 : Forces 13 101 12 [1,4,0,11,0,3,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step307348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307349⟩, True.intro⟩, step307350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214733 : Forces 13 101 12 [1,4,0,0,11,3,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214734 : Forces 13 101 12 [1,4,0,0,0,3,10,6,8,11,7,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step137875 : Forces 13 101 11 [1,4,0,0,0,3,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step214730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214731⟩, step214732⟩, step214733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137876 : Forces 13 101 11 [1,4,0,0,0,3,0,6,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step77599 : Forces 13 101 10 [1,4,0,0,0,3,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step137871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137872⟩, step137873⟩, step137874⟩, True.intro⟩, step137875⟩, True.intro⟩, True.intro⟩, step137876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36765 : Forces 13 101 9 [1,4,0,0,0,3,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77599
  decide +kernel

theorem step137877 : Forces 13 101 11 [1,4,0,0,0,3,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step137878 : Forces 13 101 11 [1,4,10,0,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step214735 : Forces 13 101 12 [1,4,0,10,0,3,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214736 : Forces 13 101 12 [1,4,11,10,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307352 : Forces 13 101 13 [1,4,0,10,11,3,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307353 : Forces 13 101 13 [1,4,12,10,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307354 : Forces 13 101 13 [1,4,0,10,11,3,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step379820 : Forces 13 101 14 [1,4,0,10,11,3,0,6,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step379821 : Forces 13 101 14 [1,4,13,10,11,3,0,6,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379822 : Forces 13 101 14 [1,4,0,10,11,3,13,6,12,8,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step307355 : Forces 13 101 13 [1,4,0,10,11,3,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step379820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214737 : Forces 13 101 12 [1,4,0,10,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step307352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307354⟩, True.intro⟩, step307355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214738 : Forces 13 101 12 [1,4,0,10,0,3,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214739 : Forces 13 101 12 [1,4,0,10,0,3,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137879 : Forces 13 101 11 [1,4,0,10,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step214735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214736⟩, True.intro⟩, step214737⟩, True.intro⟩, step214738⟩, True.intro⟩, step214739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214740 : Forces 13 101 12 [1,4,0,0,10,3,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214741 : Forces 13 101 12 [1,4,11,0,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307356 : Forces 13 101 13 [1,4,0,11,10,3,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step307357 : Forces 13 101 13 [1,4,12,11,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307358 : Forces 13 101 13 [1,4,0,11,10,3,12,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step419820 : Forces 13 101 15 [1,4,0,11,10,3,0,6,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419821 : Forces 13 101 15 [1,4,14,11,10,3,0,6,12,8,7,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step419822 : Forces 13 101 15 [1,4,0,11,10,3,14,6,12,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step379823 : Forces 13 101 14 [1,4,0,11,10,3,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step419820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307359 : Forces 13 101 13 [1,4,0,11,10,3,0,6,12,8,7,2] [] Required := by
  refine advance 4 6 ?_ step379823
  decide +kernel

theorem step214742 : Forces 13 101 12 [1,4,0,11,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step307356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307358⟩, True.intro⟩, step307359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214743 : Forces 13 101 12 [1,4,0,0,10,3,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step214744 : Forces 13 101 12 [1,4,0,0,10,3,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137880 : Forces 13 101 11 [1,4,0,0,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step214740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214741⟩, step214742⟩, True.intro⟩, True.intro⟩, step214743⟩, True.intro⟩, step214744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214745 : Forces 13 101 12 [1,4,0,0,0,3,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step214746 : Forces 13 101 12 [1,4,11,0,0,3,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307360 : Forces 13 101 13 [1,4,0,11,0,3,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307361 : Forces 13 101 13 [1,4,12,11,0,3,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307362 : Forces 13 101 13 [1,4,0,11,12,3,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307363 : Forces 13 101 13 [1,4,0,11,0,3,10,6,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step214747 : Forces 13 101 12 [1,4,0,11,0,3,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step307360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307361⟩, True.intro⟩, step307362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214748 : Forces 13 101 12 [1,4,0,0,11,3,10,6,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step214749 : Forces 13 101 12 [1,4,0,0,0,3,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137881 : Forces 13 101 11 [1,4,0,0,0,3,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step214745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214746⟩, step214747⟩, step214748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137882 : Forces 13 101 11 [1,4,0,0,0,3,0,6,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step77600 : Forces 13 101 10 [1,4,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step137877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137878⟩, step137879⟩, step137880⟩, True.intro⟩, step137881⟩, True.intro⟩, step137882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36766 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step77600
  decide +kernel

theorem step16451 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step36760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36761⟩, step36762⟩, step36763⟩, True.intro⟩, step36764⟩, True.intro⟩, step36765⟩, step36766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16452 : Forces 13 101 8 [1,4,0,0,0,3,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
