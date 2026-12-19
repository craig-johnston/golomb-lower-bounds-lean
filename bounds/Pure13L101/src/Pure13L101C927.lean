import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70952 : Forces 13 101 10 [1,3,0,0,0,7,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128820 : Forces 13 101 11 [1,3,9,0,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step203305 : Forces 13 101 12 [1,3,9,10,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step203306 : Forces 13 101 12 [1,3,9,10,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step203307 : Forces 13 101 12 [1,3,9,10,0,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step415720 : Forces 13 101 15 [1,3,9,10,0,7,0,5,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437004 : Forces 13 101 16 [1,3,9,10,14,7,0,5,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437005 : Forces 13 101 16 [1,3,9,10,14,7,15,5,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step437006 : Forces 13 101 16 [1,3,9,10,14,7,0,5,11,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step415721 : Forces 13 101 15 [1,3,9,10,14,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step437004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437005⟩, True.intro⟩, True.intro⟩, step437006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415722 : Forces 13 101 15 [1,3,9,10,0,7,14,5,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step415723 : Forces 13 101 15 [1,3,9,10,0,7,0,5,11,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step372346 : Forces 13 101 14 [1,3,9,10,0,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step415720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415721⟩, True.intro⟩, step415722⟩, True.intro⟩, True.intro⟩, step415723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294087 : Forces 13 101 13 [1,3,9,10,0,7,0,5,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step372346
  decide +kernel

theorem step203308 : Forces 13 101 12 [1,3,9,10,0,7,0,5,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step294087
  decide +kernel

theorem step203309 : Forces 13 101 12 [1,3,9,10,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step128821 : Forces 13 101 11 [1,3,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203306⟩, True.intro⟩, step203307⟩, True.intro⟩, step203308⟩, step203309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203310 : Forces 13 101 12 [1,3,9,0,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step415724 : Forces 13 101 15 [1,3,9,11,10,7,0,5,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step415725 : Forces 13 101 15 [1,3,9,11,10,7,14,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437007 : Forces 13 101 16 [1,3,9,11,10,7,0,5,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437008 : Forces 13 101 16 [1,3,9,11,10,7,15,5,14,0,6,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step437009 : Forces 13 101 16 [1,3,9,11,10,7,0,5,14,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step415726 : Forces 13 101 15 [1,3,9,11,10,7,0,5,14,0,6,2] [] Required := by
  refine splitGap ?_ step437007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437008⟩, True.intro⟩, True.intro⟩, step437009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415727 : Forces 13 101 15 [1,3,9,11,10,7,0,5,0,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step372347 : Forces 13 101 14 [1,3,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step415724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415725⟩, True.intro⟩, step415726⟩, step415727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294088 : Forces 13 101 13 [1,3,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step372347
  decide +kernel

theorem step203311 : Forces 13 101 12 [1,3,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step294088
  decide +kernel

theorem step203312 : Forces 13 101 12 [1,3,9,0,10,7,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step203313 : Forces 13 101 12 [1,3,9,0,10,7,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step203314 : Forces 13 101 12 [1,3,9,0,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128822 : Forces 13 101 11 [1,3,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203311⟩, True.intro⟩, True.intro⟩, step203312⟩, True.intro⟩, step203313⟩, step203314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128823 : Forces 13 101 11 [1,3,9,0,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step128824 : Forces 13 101 11 [1,3,9,0,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step203315 : Forces 13 101 12 [1,3,9,0,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step203316 : Forces 13 101 12 [1,3,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step203317 : Forces 13 101 12 [1,3,9,0,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203318 : Forces 13 101 12 [1,3,9,0,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step203319 : Forces 13 101 12 [1,3,9,0,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128825 : Forces 13 101 11 [1,3,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203316⟩, step203317⟩, True.intro⟩, step203318⟩, True.intro⟩, step203319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70953 : Forces 13 101 10 [1,3,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128821⟩, step128822⟩, True.intro⟩, step128823⟩, True.intro⟩, step128824⟩, step128825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128826 : Forces 13 101 11 [1,3,0,9,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203320 : Forces 13 101 12 [1,3,10,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step294089 : Forces 13 101 13 [1,3,10,9,11,7,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294090 : Forces 13 101 13 [1,3,10,9,11,7,12,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step294091 : Forces 13 101 13 [1,3,10,9,11,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step294092 : Forces 13 101 13 [1,3,10,9,11,7,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203321 : Forces 13 101 12 [1,3,10,9,11,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294090⟩, True.intro⟩, step294091⟩, step294092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203322 : Forces 13 101 12 [1,3,10,9,0,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step294093 : Forces 13 101 13 [1,3,10,9,0,7,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step294094 : Forces 13 101 13 [1,3,10,9,12,7,0,5,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step294095 : Forces 13 101 13 [1,3,10,9,0,7,12,5,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step294096 : Forces 13 101 13 [1,3,10,9,0,7,0,5,11,12,6,2] [] Required := by
  refine collision 0 4 8 10 23 ?_
  decide +kernel

theorem step203323 : Forces 13 101 12 [1,3,10,9,0,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step294093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294094⟩, True.intro⟩, step294095⟩, True.intro⟩, True.intro⟩, step294096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203324 : Forces 13 101 12 [1,3,10,9,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step128827 : Forces 13 101 11 [1,3,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203321⟩, True.intro⟩, step203322⟩, True.intro⟩, step203323⟩, step203324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203325 : Forces 13 101 12 [1,3,0,9,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294097 : Forces 13 101 13 [1,3,11,9,10,7,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294098 : Forces 13 101 13 [1,3,11,9,10,7,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step294099 : Forces 13 101 13 [1,3,11,9,10,7,0,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294100 : Forces 13 101 13 [1,3,11,9,10,7,0,5,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step203326 : Forces 13 101 12 [1,3,11,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294098⟩, True.intro⟩, step294099⟩, step294100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294101 : Forces 13 101 13 [1,3,0,9,10,7,11,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294102 : Forces 13 101 13 [1,3,12,9,10,7,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step294103 : Forces 13 101 13 [1,3,0,9,10,7,11,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294104 : Forces 13 101 13 [1,3,0,9,10,7,11,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203327 : Forces 13 101 12 [1,3,0,9,10,7,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294103⟩, step294104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294105 : Forces 13 101 13 [1,3,0,9,10,7,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294106 : Forces 13 101 13 [1,3,12,9,10,7,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294107 : Forces 13 101 13 [1,3,0,9,10,7,12,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step372348 : Forces 13 101 14 [1,3,0,9,10,7,0,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step372349 : Forces 13 101 14 [1,3,13,9,10,7,0,5,11,12,6,2] [] Required := by
  refine collision 0 5 7 12 36 ?_
  decide +kernel

theorem step372350 : Forces 13 101 14 [1,3,0,9,10,7,13,5,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step294108 : Forces 13 101 13 [1,3,0,9,10,7,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203328 : Forces 13 101 12 [1,3,0,9,10,7,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step294105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294107⟩, True.intro⟩, True.intro⟩, step294108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203329 : Forces 13 101 12 [1,3,0,9,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128828 : Forces 13 101 11 [1,3,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203327⟩, True.intro⟩, step203328⟩, step203329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203330 : Forces 13 101 12 [1,3,0,9,0,7,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203331 : Forces 13 101 12 [1,3,11,9,0,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step294109 : Forces 13 101 13 [1,3,0,9,11,7,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294110 : Forces 13 101 13 [1,3,12,9,11,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step294111 : Forces 13 101 13 [1,3,0,9,11,7,10,5,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294112 : Forces 13 101 13 [1,3,0,9,11,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203332 : Forces 13 101 12 [1,3,0,9,11,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294111⟩, step294112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294113 : Forces 13 101 13 [1,3,0,9,0,7,10,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294114 : Forces 13 101 13 [1,3,12,9,0,7,10,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372351 : Forces 13 101 14 [1,3,0,9,12,7,10,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372352 : Forces 13 101 14 [1,3,13,9,12,7,10,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372353 : Forces 13 101 14 [1,3,0,9,12,7,10,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294115 : Forces 13 101 13 [1,3,0,9,12,7,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372354 : Forces 13 101 14 [1,3,0,9,0,7,10,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step372355 : Forces 13 101 14 [1,3,13,9,0,7,10,5,11,12,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372356 : Forces 13 101 14 [1,3,0,9,13,7,10,5,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step294116 : Forces 13 101 13 [1,3,0,9,0,7,10,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372355⟩, True.intro⟩, step372356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203333 : Forces 13 101 12 [1,3,0,9,0,7,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step294113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294114⟩, True.intro⟩, step294115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203334 : Forces 13 101 12 [1,3,0,9,0,7,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128829 : Forces 13 101 11 [1,3,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203331⟩, True.intro⟩, step203332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203333⟩, step203334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203335 : Forces 13 101 12 [1,3,0,9,0,7,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203336 : Forces 13 101 12 [1,3,11,9,0,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294117 : Forces 13 101 13 [1,3,0,9,11,7,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294118 : Forces 13 101 13 [1,3,12,9,11,7,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294119 : Forces 13 101 13 [1,3,0,9,11,7,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step294120 : Forces 13 101 13 [1,3,0,9,11,7,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203337 : Forces 13 101 12 [1,3,0,9,11,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294119⟩, True.intro⟩, True.intro⟩, step294120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294121 : Forces 13 101 13 [1,3,0,9,0,7,11,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294122 : Forces 13 101 13 [1,3,12,9,0,7,11,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372357 : Forces 13 101 14 [1,3,0,9,12,7,11,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372358 : Forces 13 101 14 [1,3,13,9,12,7,11,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step372359 : Forces 13 101 14 [1,3,0,9,12,7,11,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294123 : Forces 13 101 13 [1,3,0,9,12,7,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294124 : Forces 13 101 13 [1,3,0,9,0,7,11,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203338 : Forces 13 101 12 [1,3,0,9,0,7,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294122⟩, True.intro⟩, step294123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294125 : Forces 13 101 13 [1,3,0,9,0,7,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294126 : Forces 13 101 13 [1,3,12,9,0,7,0,5,10,11,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step294127 : Forces 13 101 13 [1,3,0,9,12,7,0,5,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294128 : Forces 13 101 13 [1,3,0,9,0,7,12,5,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step203339 : Forces 13 101 12 [1,3,0,9,0,7,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step294125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294126⟩, True.intro⟩, step294127⟩, True.intro⟩, step294128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128830 : Forces 13 101 11 [1,3,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203336⟩, True.intro⟩, step203337⟩, True.intro⟩, step203338⟩, True.intro⟩, True.intro⟩, step203339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203340 : Forces 13 101 12 [1,3,0,9,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203341 : Forces 13 101 12 [1,3,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step203342 : Forces 13 101 12 [1,3,0,9,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203343 : Forces 13 101 12 [1,3,0,9,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step203344 : Forces 13 101 12 [1,3,0,9,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128831 : Forces 13 101 11 [1,3,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203341⟩, True.intro⟩, step203342⟩, True.intro⟩, step203343⟩, True.intro⟩, step203344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70954 : Forces 13 101 10 [1,3,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128827⟩, True.intro⟩, step128828⟩, True.intro⟩, step128829⟩, True.intro⟩, step128830⟩, step128831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128832 : Forces 13 101 11 [1,3,0,0,9,7,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203345 : Forces 13 101 12 [1,3,10,0,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step294129 : Forces 13 101 13 [1,3,10,11,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294130 : Forces 13 101 13 [1,3,10,11,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step294131 : Forces 13 101 13 [1,3,10,11,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step294132 : Forces 13 101 13 [1,3,10,11,9,7,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203346 : Forces 13 101 12 [1,3,10,11,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294130⟩, True.intro⟩, step294131⟩, step294132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203347 : Forces 13 101 12 [1,3,10,0,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step203348 : Forces 13 101 12 [1,3,10,0,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step294133 : Forces 13 101 13 [1,3,10,0,9,7,0,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step437010 : Forces 13 101 16 [1,3,10,12,9,7,0,5,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437011 : Forces 13 101 16 [1,3,10,12,9,7,15,5,0,11,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step437012 : Forces 13 101 16 [1,3,10,12,9,7,0,5,15,11,6,2] [] Required := by
  refine collision 1 5 8 12 34 ?_
  decide +kernel

theorem step415728 : Forces 13 101 15 [1,3,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step437010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437011⟩, True.intro⟩, step437012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372360 : Forces 13 101 14 [1,3,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step415728
  decide +kernel

theorem step294134 : Forces 13 101 13 [1,3,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step372360
  decide +kernel

theorem step294135 : Forces 13 101 13 [1,3,10,0,9,7,12,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step294136 : Forces 13 101 13 [1,3,10,0,9,7,0,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203349 : Forces 13 101 12 [1,3,10,0,9,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step294133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294134⟩, True.intro⟩, True.intro⟩, step294135⟩, True.intro⟩, step294136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128833 : Forces 13 101 11 [1,3,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203346⟩, True.intro⟩, True.intro⟩, step203347⟩, True.intro⟩, step203348⟩, step203349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203350 : Forces 13 101 12 [1,3,0,10,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294137 : Forces 13 101 13 [1,3,11,10,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294138 : Forces 13 101 13 [1,3,11,10,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step294139 : Forces 13 101 13 [1,3,11,10,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step372361 : Forces 13 101 14 [1,3,11,10,9,7,0,5,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step372362 : Forces 13 101 14 [1,3,11,10,9,7,13,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step372363 : Forces 13 101 14 [1,3,11,10,9,7,0,5,13,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step294140 : Forces 13 101 13 [1,3,11,10,9,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step372361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372362⟩, True.intro⟩, step372363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203351 : Forces 13 101 12 [1,3,11,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294138⟩, True.intro⟩, step294139⟩, step294140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203352 : Forces 13 101 12 [1,3,0,10,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step203353 : Forces 13 101 12 [1,3,0,10,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203354 : Forces 13 101 12 [1,3,0,10,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128834 : Forces 13 101 11 [1,3,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203352⟩, True.intro⟩, step203353⟩, step203354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203355 : Forces 13 101 12 [1,3,0,0,9,7,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203356 : Forces 13 101 12 [1,3,11,0,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step294141 : Forces 13 101 13 [1,3,0,11,9,7,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294142 : Forces 13 101 13 [1,3,12,11,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step294143 : Forces 13 101 13 [1,3,0,11,9,7,10,5,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294144 : Forces 13 101 13 [1,3,0,11,9,7,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203357 : Forces 13 101 12 [1,3,0,11,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294143⟩, step294144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203358 : Forces 13 101 12 [1,3,0,0,9,7,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203359 : Forces 13 101 12 [1,3,0,0,9,7,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128835 : Forces 13 101 11 [1,3,0,0,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203356⟩, step203357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203358⟩, step203359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203360 : Forces 13 101 12 [1,3,0,0,9,7,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203361 : Forces 13 101 12 [1,3,11,0,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294145 : Forces 13 101 13 [1,3,0,11,9,7,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294146 : Forces 13 101 13 [1,3,12,11,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294147 : Forces 13 101 13 [1,3,0,11,9,7,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step294148 : Forces 13 101 13 [1,3,0,11,9,7,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step203362 : Forces 13 101 12 [1,3,0,11,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294147⟩, True.intro⟩, True.intro⟩, step294148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203363 : Forces 13 101 12 [1,3,0,0,9,7,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step294149 : Forces 13 101 13 [1,3,0,0,9,7,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294150 : Forces 13 101 13 [1,3,12,0,9,7,0,5,10,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294151 : Forces 13 101 13 [1,3,0,12,9,7,0,5,10,11,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step294152 : Forces 13 101 13 [1,3,0,0,9,7,12,5,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step203364 : Forces 13 101 12 [1,3,0,0,9,7,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step294149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294150⟩, step294151⟩, True.intro⟩, True.intro⟩, step294152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128836 : Forces 13 101 11 [1,3,0,0,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203361⟩, step203362⟩, True.intro⟩, True.intro⟩, step203363⟩, True.intro⟩, True.intro⟩, step203364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128837 : Forces 13 101 11 [1,3,0,0,9,7,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70955 : Forces 13 101 10 [1,3,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128833⟩, step128834⟩, True.intro⟩, True.intro⟩, step128835⟩, True.intro⟩, step128836⟩, step128837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128838 : Forces 13 101 11 [1,3,0,0,0,7,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step128839 : Forces 13 101 11 [1,3,10,0,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203365 : Forces 13 101 12 [1,3,0,10,0,7,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203366 : Forces 13 101 12 [1,3,11,10,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203367 : Forces 13 101 12 [1,3,0,10,11,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step203368 : Forces 13 101 12 [1,3,0,10,0,7,9,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step294153 : Forces 13 101 13 [1,3,0,10,0,7,9,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294154 : Forces 13 101 13 [1,3,12,10,0,7,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294155 : Forces 13 101 13 [1,3,0,10,12,7,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294156 : Forces 13 101 13 [1,3,0,10,0,7,9,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203369 : Forces 13 101 12 [1,3,0,10,0,7,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step294153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294154⟩, True.intro⟩, step294155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128840 : Forces 13 101 11 [1,3,0,10,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203366⟩, True.intro⟩, step203367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203368⟩, step203369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203370 : Forces 13 101 12 [1,3,0,0,10,7,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203371 : Forces 13 101 12 [1,3,11,0,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203372 : Forces 13 101 12 [1,3,0,11,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step203373 : Forces 13 101 12 [1,3,0,0,10,7,9,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203374 : Forces 13 101 12 [1,3,0,0,10,7,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128841 : Forces 13 101 11 [1,3,0,0,10,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203371⟩, step203372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203373⟩, step203374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203375 : Forces 13 101 12 [1,3,0,0,0,7,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203376 : Forces 13 101 12 [1,3,11,0,0,7,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294157 : Forces 13 101 13 [1,3,0,11,0,7,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294158 : Forces 13 101 13 [1,3,12,11,0,7,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372364 : Forces 13 101 14 [1,3,0,11,12,7,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372365 : Forces 13 101 14 [1,3,13,11,12,7,9,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step372366 : Forces 13 101 14 [1,3,0,11,12,7,9,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step294159 : Forces 13 101 13 [1,3,0,11,12,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294160 : Forces 13 101 13 [1,3,0,11,0,7,9,5,10,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step203377 : Forces 13 101 12 [1,3,0,11,0,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294158⟩, True.intro⟩, step294159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294161 : Forces 13 101 13 [1,3,0,0,11,7,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294162 : Forces 13 101 13 [1,3,12,0,11,7,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372367 : Forces 13 101 14 [1,3,0,12,11,7,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372368 : Forces 13 101 14 [1,3,13,12,11,7,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step372369 : Forces 13 101 14 [1,3,0,12,11,7,9,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step294163 : Forces 13 101 13 [1,3,0,12,11,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294164 : Forces 13 101 13 [1,3,0,0,11,7,9,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203378 : Forces 13 101 12 [1,3,0,0,11,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294162⟩, step294163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203379 : Forces 13 101 12 [1,3,0,0,0,7,9,5,10,11,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step128842 : Forces 13 101 11 [1,3,0,0,0,7,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203376⟩, step203377⟩, step203378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128843 : Forces 13 101 11 [1,3,0,0,0,7,9,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step70956 : Forces 13 101 10 [1,3,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128839⟩, step128840⟩, step128841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128842⟩, step128843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128844 : Forces 13 101 11 [1,3,0,0,0,7,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128845 : Forces 13 101 11 [1,3,10,0,0,7,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step203380 : Forces 13 101 12 [1,3,0,10,0,7,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203381 : Forces 13 101 12 [1,3,11,10,0,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294165 : Forces 13 101 13 [1,3,0,10,11,7,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372370 : Forces 13 101 14 [1,3,12,10,11,7,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372371 : Forces 13 101 14 [1,3,12,10,11,7,13,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step372372 : Forces 13 101 14 [1,3,12,10,11,7,0,5,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294166 : Forces 13 101 13 [1,3,12,10,11,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372371⟩, True.intro⟩, True.intro⟩, step372372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372373 : Forces 13 101 14 [1,3,0,10,11,7,12,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372374 : Forces 13 101 14 [1,3,13,10,11,7,12,5,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step372375 : Forces 13 101 14 [1,3,0,10,11,7,12,5,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294167 : Forces 13 101 13 [1,3,0,10,11,7,12,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294168 : Forces 13 101 13 [1,3,0,10,11,7,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203382 : Forces 13 101 12 [1,3,0,10,11,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294167⟩, True.intro⟩, True.intro⟩, step294168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294169 : Forces 13 101 13 [1,3,0,10,0,7,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294170 : Forces 13 101 13 [1,3,12,10,0,7,11,5,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step372376 : Forces 13 101 14 [1,3,0,10,12,7,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372377 : Forces 13 101 14 [1,3,13,10,12,7,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372378 : Forces 13 101 14 [1,3,0,10,12,7,11,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294171 : Forces 13 101 13 [1,3,0,10,12,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294172 : Forces 13 101 13 [1,3,0,10,0,7,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203383 : Forces 13 101 12 [1,3,0,10,0,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294170⟩, True.intro⟩, step294171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294173 : Forces 13 101 13 [1,3,0,10,0,7,0,5,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294174 : Forces 13 101 13 [1,3,12,10,0,7,0,5,9,11,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step294175 : Forces 13 101 13 [1,3,0,10,12,7,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294176 : Forces 13 101 13 [1,3,0,10,0,7,12,5,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step203384 : Forces 13 101 12 [1,3,0,10,0,7,0,5,9,11,6,2] [] Required := by
  refine splitGap ?_ step294173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294174⟩, True.intro⟩, step294175⟩, True.intro⟩, step294176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128846 : Forces 13 101 11 [1,3,0,10,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203381⟩, True.intro⟩, step203382⟩, True.intro⟩, step203383⟩, True.intro⟩, True.intro⟩, step203384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203385 : Forces 13 101 12 [1,3,0,0,10,7,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203386 : Forces 13 101 12 [1,3,11,0,10,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294177 : Forces 13 101 13 [1,3,0,11,10,7,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372379 : Forces 13 101 14 [1,3,12,11,10,7,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372380 : Forces 13 101 14 [1,3,12,11,10,7,13,5,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step372381 : Forces 13 101 14 [1,3,12,11,10,7,0,5,9,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step294178 : Forces 13 101 13 [1,3,12,11,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372380⟩, True.intro⟩, True.intro⟩, step372381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294179 : Forces 13 101 13 [1,3,0,11,10,7,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step294180 : Forces 13 101 13 [1,3,0,11,10,7,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step203387 : Forces 13 101 12 [1,3,0,11,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294179⟩, True.intro⟩, True.intro⟩, step294180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294181 : Forces 13 101 13 [1,3,0,0,10,7,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294182 : Forces 13 101 13 [1,3,12,0,10,7,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step372382 : Forces 13 101 14 [1,3,0,12,10,7,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372383 : Forces 13 101 14 [1,3,13,12,10,7,11,5,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step372384 : Forces 13 101 14 [1,3,0,12,10,7,11,5,9,13,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step294183 : Forces 13 101 13 [1,3,0,12,10,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294184 : Forces 13 101 13 [1,3,0,0,10,7,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203388 : Forces 13 101 12 [1,3,0,0,10,7,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294182⟩, step294183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203389 : Forces 13 101 12 [1,3,0,0,10,7,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128847 : Forces 13 101 11 [1,3,0,0,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203386⟩, step203387⟩, True.intro⟩, True.intro⟩, step203388⟩, True.intro⟩, True.intro⟩, step203389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203390 : Forces 13 101 12 [1,3,0,0,0,7,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step203391 : Forces 13 101 12 [1,3,11,0,0,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294185 : Forces 13 101 13 [1,3,0,11,0,7,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294186 : Forces 13 101 13 [1,3,12,11,0,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372385 : Forces 13 101 14 [1,3,0,11,12,7,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372386 : Forces 13 101 14 [1,3,13,11,12,7,10,5,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step372387 : Forces 13 101 14 [1,3,0,11,12,7,10,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294187 : Forces 13 101 13 [1,3,0,11,12,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294188 : Forces 13 101 13 [1,3,0,11,0,7,10,5,9,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step203392 : Forces 13 101 12 [1,3,0,11,0,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294186⟩, True.intro⟩, step294187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294189 : Forces 13 101 13 [1,3,0,0,11,7,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294190 : Forces 13 101 13 [1,3,12,0,11,7,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372388 : Forces 13 101 14 [1,3,0,12,11,7,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372389 : Forces 13 101 14 [1,3,13,12,11,7,10,5,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step372390 : Forces 13 101 14 [1,3,0,12,11,7,10,5,9,13,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step294191 : Forces 13 101 13 [1,3,0,12,11,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294192 : Forces 13 101 13 [1,3,0,0,11,7,10,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203393 : Forces 13 101 12 [1,3,0,0,11,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294190⟩, step294191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203394 : Forces 13 101 12 [1,3,0,0,0,7,10,5,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128848 : Forces 13 101 11 [1,3,0,0,0,7,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203391⟩, step203392⟩, step203393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128849 : Forces 13 101 11 [1,3,0,0,0,7,0,5,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step70957 : Forces 13 101 10 [1,3,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step128844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128845⟩, step128846⟩, step128847⟩, True.intro⟩, step128848⟩, True.intro⟩, True.intro⟩, step128849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128850 : Forces 13 101 11 [1,3,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step203395 : Forces 13 101 12 [1,3,10,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step203396 : Forces 13 101 12 [1,3,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step203397 : Forces 13 101 12 [1,3,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step203398 : Forces 13 101 12 [1,3,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525281a48841842082102),(1666,p 0x1325281a2108),(1667,p 0x25291a2108)] ?_
  decide +kernel

theorem step203399 : Forces 13 101 12 [1,3,10,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step128851 : Forces 13 101 11 [1,3,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step203395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203396⟩, step203397⟩, True.intro⟩, step203398⟩, True.intro⟩, step203399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203400 : Forces 13 101 12 [1,3,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203401 : Forces 13 101 12 [1,3,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step294193 : Forces 13 101 13 [1,3,0,10,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294194 : Forces 13 101 13 [1,3,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step294195 : Forces 13 101 13 [1,3,0,10,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step294196 : Forces 13 101 13 [1,3,0,10,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step203402 : Forces 13 101 12 [1,3,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step294193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294195⟩, True.intro⟩, step294196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294197 : Forces 13 101 13 [1,3,0,10,0,7,11,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step294198 : Forces 13 101 13 [1,3,12,10,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step372391 : Forces 13 101 14 [1,3,0,10,12,7,11,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372392 : Forces 13 101 14 [1,3,13,10,12,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372393 : Forces 13 101 14 [1,3,0,10,12,7,11,5,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step294199 : Forces 13 101 13 [1,3,0,10,12,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294200 : Forces 13 101 13 [1,3,0,10,0,7,11,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step203403 : Forces 13 101 12 [1,3,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step294197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294198⟩, True.intro⟩, step294199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294201 : Forces 13 101 13 [1,3,0,10,0,7,0,5,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294202 : Forces 13 101 13 [1,3,12,10,0,7,0,5,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step372394 : Forces 13 101 14 [1,3,0,10,12,7,0,5,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step372395 : Forces 13 101 14 [1,3,13,10,12,7,0,5,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372396 : Forces 13 101 14 [1,3,0,10,12,7,13,5,11,9,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step294203 : Forces 13 101 13 [1,3,0,10,12,7,0,5,11,9,6,2] [] Required := by
  refine splitGap ?_ step372394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294204 : Forces 13 101 13 [1,3,0,10,0,7,12,5,11,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step203404 : Forces 13 101 12 [1,3,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine splitGap ?_ step294201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294202⟩, True.intro⟩, step294203⟩, True.intro⟩, step294204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128852 : Forces 13 101 11 [1,3,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step203400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203401⟩, True.intro⟩, step203402⟩, True.intro⟩, step203403⟩, True.intro⟩, step203404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128853 : Forces 13 101 11 [1,3,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step128854 : Forces 13 101 11 [1,3,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step128855 : Forces 13 101 11 [1,3,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70958 : Forces 13 101 10 [1,3,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128851⟩, step128852⟩, step128853⟩, True.intro⟩, step128854⟩, True.intro⟩, step128855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33058 : Forces 13 101 9 [1,3,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step70952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70953⟩, step70954⟩, step70955⟩, True.intro⟩, step70956⟩, True.intro⟩, step70957⟩, step70958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14631 : Forces 13 101 8 [1,3,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33058
  decide +kernel

end Pure13L101
