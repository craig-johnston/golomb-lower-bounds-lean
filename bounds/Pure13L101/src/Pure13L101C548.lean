import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116074 : Forces 13 101 11 [1,3,9,0,6,0,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step116075 : Forces 13 101 11 [1,3,9,10,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step116076 : Forces 13 101 11 [1,3,9,0,6,10,0,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb92948739c2108),(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step184694 : Forces 13 101 12 [1,3,9,0,6,0,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step184695 : Forces 13 101 12 [1,3,9,11,6,0,10,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step184696 : Forces 13 101 12 [1,3,9,0,6,11,10,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step409478 : Forces 13 101 15 [1,3,9,0,6,0,10,8,11,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409479 : Forces 13 101 15 [1,3,9,14,6,0,10,8,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step434571 : Forces 13 101 16 [1,3,9,0,6,14,10,8,11,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434572 : Forces 13 101 16 [1,3,9,15,6,14,10,8,11,0,2,5] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step445330 : Forces 13 101 17 [1,3,9,0,6,14,10,8,11,15,2,5] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step445331 : Forces 13 101 17 [1,3,9,16,6,14,10,8,11,15,2,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step434573 : Forces 13 101 16 [1,3,9,0,6,14,10,8,11,15,2,5] [] Required := by
  refine splitGap ?_ step445330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409480 : Forces 13 101 15 [1,3,9,0,6,14,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step434571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409481 : Forces 13 101 15 [1,3,9,0,6,0,10,8,11,14,2,5] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step359919 : Forces 13 101 14 [1,3,9,0,6,0,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step409478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409479⟩, True.intro⟩, step409480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272595 : Forces 13 101 13 [1,3,9,0,6,0,10,8,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step359919
  decide +kernel

theorem step184697 : Forces 13 101 12 [1,3,9,0,6,0,10,8,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step272595
  decide +kernel

theorem step184698 : Forces 13 101 12 [1,3,9,0,6,0,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116077 : Forces 13 101 11 [1,3,9,0,6,0,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184695⟩, True.intro⟩, step184696⟩, True.intro⟩, True.intro⟩, step184697⟩, step184698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184699 : Forces 13 101 12 [1,3,9,0,6,0,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step184700 : Forces 13 101 12 [1,3,9,11,6,0,0,8,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step184701 : Forces 13 101 12 [1,3,9,0,6,11,0,8,10,0,2,5] [] Required := by
  refine priced 10 [(1,p 0xc98a48b520990730839468a41852082902),(1,p 0x16a50739c2108),(2,p 0x39ce)] ?_
  decide +kernel

theorem step409482 : Forces 13 101 15 [1,3,9,0,6,0,11,8,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409483 : Forces 13 101 15 [1,3,9,14,6,0,11,8,10,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step434574 : Forces 13 101 16 [1,3,9,0,6,14,11,8,10,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434575 : Forces 13 101 16 [1,3,9,15,6,14,11,8,10,0,2,5] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step434576 : Forces 13 101 16 [1,3,9,0,6,14,11,8,10,15,2,5] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step409484 : Forces 13 101 15 [1,3,9,0,6,14,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step434574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409485 : Forces 13 101 15 [1,3,9,0,6,0,11,8,10,14,2,5] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step359920 : Forces 13 101 14 [1,3,9,0,6,0,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step409482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409483⟩, True.intro⟩, step409484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272596 : Forces 13 101 13 [1,3,9,0,6,0,11,8,10,0,2,5] [] Required := by
  refine advance 0 3 ?_ step359920
  decide +kernel

theorem step184702 : Forces 13 101 12 [1,3,9,0,6,0,11,8,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step272596
  decide +kernel

theorem step184703 : Forces 13 101 12 [1,3,9,0,6,0,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116078 : Forces 13 101 11 [1,3,9,0,6,0,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184700⟩, True.intro⟩, step184701⟩, step184702⟩, True.intro⟩, True.intro⟩, step184703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116079 : Forces 13 101 11 [1,3,9,0,6,0,0,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62790 : Forces 13 101 10 [1,3,9,0,6,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116075⟩, True.intro⟩, step116076⟩, step116077⟩, True.intro⟩, step116078⟩, step116079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116080 : Forces 13 101 11 [1,3,0,9,6,0,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step116081 : Forces 13 101 11 [1,3,10,9,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step184704 : Forces 13 101 12 [1,3,0,9,6,10,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184705 : Forces 13 101 12 [1,3,11,9,6,10,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272597 : Forces 13 101 13 [1,3,0,9,6,10,11,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272598 : Forces 13 101 13 [1,3,12,9,6,10,11,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step359921 : Forces 13 101 14 [1,3,0,9,6,10,11,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359922 : Forces 13 101 14 [1,3,13,9,6,10,11,8,12,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359923 : Forces 13 101 14 [1,3,0,9,6,10,11,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272599 : Forces 13 101 13 [1,3,0,9,6,10,11,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step359921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272600 : Forces 13 101 13 [1,3,0,9,6,10,11,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184706 : Forces 13 101 12 [1,3,0,9,6,10,11,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272599⟩, step272600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272601 : Forces 13 101 13 [1,3,0,9,6,10,0,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272602 : Forces 13 101 13 [1,3,12,9,6,10,0,8,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step359924 : Forces 13 101 14 [1,3,0,9,6,10,12,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359925 : Forces 13 101 14 [1,3,13,9,6,10,12,8,11,0,2,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step359926 : Forces 13 101 14 [1,3,0,9,6,10,12,8,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272603 : Forces 13 101 13 [1,3,0,9,6,10,12,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step359924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272604 : Forces 13 101 13 [1,3,0,9,6,10,0,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184707 : Forces 13 101 12 [1,3,0,9,6,10,0,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272603⟩, True.intro⟩, True.intro⟩, step272604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272605 : Forces 13 101 13 [1,3,0,9,6,10,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272606 : Forces 13 101 13 [1,3,12,9,6,10,0,8,0,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step409486 : Forces 13 101 15 [1,3,0,9,6,10,12,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409487 : Forces 13 101 15 [1,3,14,9,6,10,12,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409488 : Forces 13 101 15 [1,3,0,9,6,10,12,8,14,11,2,5] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step359927 : Forces 13 101 14 [1,3,0,9,6,10,12,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272607 : Forces 13 101 13 [1,3,0,9,6,10,12,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359927
  decide +kernel

theorem step272608 : Forces 13 101 13 [1,3,0,9,6,10,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184708 : Forces 13 101 12 [1,3,0,9,6,10,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272607⟩, True.intro⟩, step272608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116082 : Forces 13 101 11 [1,3,0,9,6,10,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184706⟩, True.intro⟩, step184707⟩, step184708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184709 : Forces 13 101 12 [1,3,0,9,6,0,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184710 : Forces 13 101 12 [1,3,11,9,6,0,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272609 : Forces 13 101 13 [1,3,0,9,6,11,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272610 : Forces 13 101 13 [1,3,12,9,6,11,10,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step359928 : Forces 13 101 14 [1,3,0,9,6,11,10,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359929 : Forces 13 101 14 [1,3,13,9,6,11,10,8,12,0,2,5] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step359930 : Forces 13 101 14 [1,3,0,9,6,11,10,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272611 : Forces 13 101 13 [1,3,0,9,6,11,10,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step359928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359931 : Forces 13 101 14 [1,3,0,9,6,11,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359932 : Forces 13 101 14 [1,3,13,9,6,11,10,8,0,12,2,5] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step359933 : Forces 13 101 14 [1,3,0,9,6,11,10,8,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step272612 : Forces 13 101 13 [1,3,0,9,6,11,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step359931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184711 : Forces 13 101 12 [1,3,0,9,6,11,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272611⟩, step272612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272613 : Forces 13 101 13 [1,3,0,9,6,0,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272614 : Forces 13 101 13 [1,3,12,9,6,0,10,8,11,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step272615 : Forces 13 101 13 [1,3,0,9,6,12,10,8,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272616 : Forces 13 101 13 [1,3,0,9,6,0,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184712 : Forces 13 101 12 [1,3,0,9,6,0,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272614⟩, True.intro⟩, True.intro⟩, step272615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184713 : Forces 13 101 12 [1,3,0,9,6,0,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116083 : Forces 13 101 11 [1,3,0,9,6,0,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184710⟩, True.intro⟩, True.intro⟩, step184711⟩, True.intro⟩, True.intro⟩, step184712⟩, step184713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184714 : Forces 13 101 12 [1,3,0,9,6,0,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184715 : Forces 13 101 12 [1,3,11,9,6,0,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272617 : Forces 13 101 13 [1,3,0,9,6,11,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272618 : Forces 13 101 13 [1,3,12,9,6,11,0,8,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step359934 : Forces 13 101 14 [1,3,0,9,6,11,12,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359935 : Forces 13 101 14 [1,3,13,9,6,11,12,8,10,0,2,5] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step359936 : Forces 13 101 14 [1,3,0,9,6,11,12,8,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272619 : Forces 13 101 13 [1,3,0,9,6,11,12,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step359934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359937 : Forces 13 101 14 [1,3,0,9,6,11,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359938 : Forces 13 101 14 [1,3,13,9,6,11,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step359939 : Forces 13 101 14 [1,3,0,9,6,11,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step272620 : Forces 13 101 13 [1,3,0,9,6,11,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step359937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184716 : Forces 13 101 12 [1,3,0,9,6,11,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272619⟩, True.intro⟩, True.intro⟩, step272620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272621 : Forces 13 101 13 [1,3,0,9,6,0,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272622 : Forces 13 101 13 [1,3,12,9,6,0,11,8,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step272623 : Forces 13 101 13 [1,3,0,9,6,12,11,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step272624 : Forces 13 101 13 [1,3,0,9,6,0,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184717 : Forces 13 101 12 [1,3,0,9,6,0,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272622⟩, True.intro⟩, True.intro⟩, step272623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184718 : Forces 13 101 12 [1,3,0,9,6,0,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116084 : Forces 13 101 11 [1,3,0,9,6,0,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184715⟩, True.intro⟩, True.intro⟩, step184716⟩, step184717⟩, True.intro⟩, True.intro⟩, step184718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184719 : Forces 13 101 12 [1,3,0,9,6,0,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step184720 : Forces 13 101 12 [1,3,11,9,6,0,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step184721 : Forces 13 101 12 [1,3,0,9,6,11,0,8,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step359940 : Forces 13 101 14 [1,3,0,9,6,0,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359941 : Forces 13 101 14 [1,3,13,9,6,0,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359942 : Forces 13 101 14 [1,3,0,9,6,13,11,8,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step409489 : Forces 13 101 15 [1,3,0,9,6,0,11,8,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409490 : Forces 13 101 15 [1,3,14,9,6,0,11,8,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409491 : Forces 13 101 15 [1,3,0,9,6,14,11,8,13,10,2,5] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step359943 : Forces 13 101 14 [1,3,0,9,6,0,11,8,13,10,2,5] [] Required := by
  refine splitGap ?_ step409489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409490⟩, True.intro⟩, True.intro⟩, step409491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272625 : Forces 13 101 13 [1,3,0,9,6,0,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step359940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359941⟩, True.intro⟩, True.intro⟩, step359942⟩, True.intro⟩, True.intro⟩, step359943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184722 : Forces 13 101 12 [1,3,0,9,6,0,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272625
  decide +kernel

theorem step184723 : Forces 13 101 12 [1,3,0,9,6,0,0,8,11,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step116085 : Forces 13 101 11 [1,3,0,9,6,0,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step184719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184720⟩, True.intro⟩, True.intro⟩, step184721⟩, step184722⟩, True.intro⟩, step184723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62791 : Forces 13 101 10 [1,3,0,9,6,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116081⟩, True.intro⟩, True.intro⟩, step116082⟩, step116083⟩, True.intro⟩, step116084⟩, step116085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116086 : Forces 13 101 11 [1,3,0,0,6,9,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step184724 : Forces 13 101 12 [1,3,10,0,6,9,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step184725 : Forces 13 101 12 [1,3,10,11,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step272626 : Forces 13 101 13 [1,3,10,0,6,9,11,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step272627 : Forces 13 101 13 [1,3,10,12,6,9,11,8,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272628 : Forces 13 101 13 [1,3,10,0,6,9,11,8,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272629 : Forces 13 101 13 [1,3,10,0,6,9,11,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184726 : Forces 13 101 12 [1,3,10,0,6,9,11,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272628⟩, step272629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272630 : Forces 13 101 13 [1,3,10,0,6,9,0,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step272631 : Forces 13 101 13 [1,3,10,12,6,9,0,8,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445332 : Forces 13 101 17 [1,3,10,0,6,9,12,8,11,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445333 : Forces 13 101 17 [1,3,10,16,6,9,12,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445334 : Forces 13 101 17 [1,3,10,0,6,9,12,8,11,16,2,5] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step434577 : Forces 13 101 16 [1,3,10,0,6,9,12,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step445332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409492 : Forces 13 101 15 [1,3,10,0,6,9,12,8,11,0,2,5] [] Required := by
  refine advance 4 6 ?_ step434577
  decide +kernel

theorem step359944 : Forces 13 101 14 [1,3,10,0,6,9,12,8,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409492
  decide +kernel

theorem step272632 : Forces 13 101 13 [1,3,10,0,6,9,12,8,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step359944
  decide +kernel

theorem step272633 : Forces 13 101 13 [1,3,10,0,6,9,0,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184727 : Forces 13 101 12 [1,3,10,0,6,9,0,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272631⟩, True.intro⟩, True.intro⟩, step272632⟩, True.intro⟩, True.intro⟩, step272633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184728 : Forces 13 101 12 [1,3,10,0,6,9,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116087 : Forces 13 101 11 [1,3,10,0,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184725⟩, True.intro⟩, True.intro⟩, step184726⟩, True.intro⟩, step184727⟩, step184728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184729 : Forces 13 101 12 [1,3,0,10,6,9,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184730 : Forces 13 101 12 [1,3,11,10,6,9,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272634 : Forces 13 101 13 [1,3,0,10,6,9,11,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272635 : Forces 13 101 13 [1,3,12,10,6,9,11,8,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272636 : Forces 13 101 13 [1,3,0,10,6,9,11,8,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step272637 : Forces 13 101 13 [1,3,0,10,6,9,11,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184731 : Forces 13 101 12 [1,3,0,10,6,9,11,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272636⟩, step272637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272638 : Forces 13 101 13 [1,3,0,10,6,9,0,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272639 : Forces 13 101 13 [1,3,12,10,6,9,0,8,11,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359945 : Forces 13 101 14 [1,3,0,10,6,9,12,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359946 : Forces 13 101 14 [1,3,13,10,6,9,12,8,11,0,2,5] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step359947 : Forces 13 101 14 [1,3,0,10,6,9,12,8,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272640 : Forces 13 101 13 [1,3,0,10,6,9,12,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step359945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272641 : Forces 13 101 13 [1,3,0,10,6,9,0,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184732 : Forces 13 101 12 [1,3,0,10,6,9,0,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272640⟩, True.intro⟩, True.intro⟩, step272641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272642 : Forces 13 101 13 [1,3,0,10,6,9,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272643 : Forces 13 101 13 [1,3,12,10,6,9,0,8,0,11,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step409493 : Forces 13 101 15 [1,3,0,10,6,9,12,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409494 : Forces 13 101 15 [1,3,14,10,6,9,12,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409495 : Forces 13 101 15 [1,3,0,10,6,9,12,8,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step359948 : Forces 13 101 14 [1,3,0,10,6,9,12,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272644 : Forces 13 101 13 [1,3,0,10,6,9,12,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359948
  decide +kernel

theorem step272645 : Forces 13 101 13 [1,3,0,10,6,9,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184733 : Forces 13 101 12 [1,3,0,10,6,9,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272644⟩, True.intro⟩, step272645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116088 : Forces 13 101 11 [1,3,0,10,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184731⟩, True.intro⟩, step184732⟩, step184733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184734 : Forces 13 101 12 [1,3,0,0,6,9,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step184735 : Forces 13 101 12 [1,3,11,0,6,9,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272646 : Forces 13 101 13 [1,3,0,11,6,9,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272647 : Forces 13 101 13 [1,3,12,11,6,9,10,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step359949 : Forces 13 101 14 [1,3,0,11,6,9,10,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359950 : Forces 13 101 14 [1,3,13,11,6,9,10,8,12,0,2,5] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step359951 : Forces 13 101 14 [1,3,0,11,6,9,10,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272648 : Forces 13 101 13 [1,3,0,11,6,9,10,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step359949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272649 : Forces 13 101 13 [1,3,0,11,6,9,10,8,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184736 : Forces 13 101 12 [1,3,0,11,6,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272648⟩, step272649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184737 : Forces 13 101 12 [1,3,0,0,6,9,10,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184738 : Forces 13 101 12 [1,3,0,0,6,9,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116089 : Forces 13 101 11 [1,3,0,0,6,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184735⟩, step184736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184737⟩, step184738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184739 : Forces 13 101 12 [1,3,0,0,6,9,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step184740 : Forces 13 101 12 [1,3,11,0,6,9,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step272650 : Forces 13 101 13 [1,3,0,11,6,9,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272651 : Forces 13 101 13 [1,3,12,11,6,9,0,8,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step359952 : Forces 13 101 14 [1,3,0,11,6,9,12,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359953 : Forces 13 101 14 [1,3,13,11,6,9,12,8,10,0,2,5] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step359954 : Forces 13 101 14 [1,3,0,11,6,9,12,8,10,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272652 : Forces 13 101 13 [1,3,0,11,6,9,12,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step359952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359955 : Forces 13 101 14 [1,3,0,11,6,9,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359956 : Forces 13 101 14 [1,3,13,11,6,9,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step359957 : Forces 13 101 14 [1,3,0,11,6,9,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step272653 : Forces 13 101 13 [1,3,0,11,6,9,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step359955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184741 : Forces 13 101 12 [1,3,0,11,6,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272652⟩, True.intro⟩, True.intro⟩, step272653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272654 : Forces 13 101 13 [1,3,0,0,6,9,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272655 : Forces 13 101 13 [1,3,12,0,6,9,11,8,10,0,2,5] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step272656 : Forces 13 101 13 [1,3,0,12,6,9,11,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272657 : Forces 13 101 13 [1,3,0,0,6,9,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184742 : Forces 13 101 12 [1,3,0,0,6,9,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272655⟩, step272656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184743 : Forces 13 101 12 [1,3,0,0,6,9,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116090 : Forces 13 101 11 [1,3,0,0,6,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184740⟩, step184741⟩, True.intro⟩, True.intro⟩, step184742⟩, True.intro⟩, True.intro⟩, step184743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184744 : Forces 13 101 12 [1,3,0,0,6,9,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step184745 : Forces 13 101 12 [1,3,11,0,6,9,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step184746 : Forces 13 101 12 [1,3,0,11,6,9,0,8,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step359958 : Forces 13 101 14 [1,3,0,0,6,9,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359959 : Forces 13 101 14 [1,3,13,0,6,9,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359960 : Forces 13 101 14 [1,3,0,13,6,9,11,8,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step409496 : Forces 13 101 15 [1,3,0,0,6,9,11,8,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step409497 : Forces 13 101 15 [1,3,14,0,6,9,11,8,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409498 : Forces 13 101 15 [1,3,0,14,6,9,11,8,13,10,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step359961 : Forces 13 101 14 [1,3,0,0,6,9,11,8,13,10,2,5] [] Required := by
  refine splitGap ?_ step409496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409497⟩, step409498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272658 : Forces 13 101 13 [1,3,0,0,6,9,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step359958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359959⟩, step359960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184747 : Forces 13 101 12 [1,3,0,0,6,9,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272658
  decide +kernel

theorem step359962 : Forces 13 101 14 [1,3,0,0,6,9,0,8,11,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step359963 : Forces 13 101 14 [1,3,13,0,6,9,0,8,11,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359964 : Forces 13 101 14 [1,3,0,13,6,9,0,8,11,10,2,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step359965 : Forces 13 101 14 [1,3,0,0,6,9,13,8,11,10,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step272659 : Forces 13 101 13 [1,3,0,0,6,9,0,8,11,10,2,5] [] Required := by
  refine splitGap ?_ step359962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359963⟩, step359964⟩, True.intro⟩, True.intro⟩, step359965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184748 : Forces 13 101 12 [1,3,0,0,6,9,0,8,11,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272659
  decide +kernel

theorem step116091 : Forces 13 101 11 [1,3,0,0,6,9,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step184744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184745⟩, step184746⟩, True.intro⟩, True.intro⟩, step184747⟩, True.intro⟩, step184748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62792 : Forces 13 101 10 [1,3,0,0,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116087⟩, step116088⟩, True.intro⟩, True.intro⟩, step116089⟩, True.intro⟩, step116090⟩, step116091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116092 : Forces 13 101 11 [1,3,0,0,6,0,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step184749 : Forces 13 101 12 [1,3,10,0,6,0,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step184750 : Forces 13 101 12 [1,3,10,11,6,0,9,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184751 : Forces 13 101 12 [1,3,10,0,6,11,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step272660 : Forces 13 101 13 [1,3,10,0,6,0,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272661 : Forces 13 101 13 [1,3,10,12,6,0,9,8,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step434578 : Forces 13 101 16 [1,3,10,0,6,12,9,8,11,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434579 : Forces 13 101 16 [1,3,10,15,6,12,9,8,11,0,2,5] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434580 : Forces 13 101 16 [1,3,10,0,6,12,9,8,11,15,2,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step409499 : Forces 13 101 15 [1,3,10,0,6,12,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step434578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359966 : Forces 13 101 14 [1,3,10,0,6,12,9,8,11,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409499
  decide +kernel

theorem step272662 : Forces 13 101 13 [1,3,10,0,6,12,9,8,11,0,2,5] [] Required := by
  refine advance 1 3 ?_ step359966
  decide +kernel

theorem step272663 : Forces 13 101 13 [1,3,10,0,6,0,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184752 : Forces 13 101 12 [1,3,10,0,6,0,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272661⟩, True.intro⟩, step272662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184753 : Forces 13 101 12 [1,3,10,0,6,0,9,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116093 : Forces 13 101 11 [1,3,10,0,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184750⟩, True.intro⟩, step184751⟩, True.intro⟩, True.intro⟩, step184752⟩, step184753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184754 : Forces 13 101 12 [1,3,0,10,6,0,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184755 : Forces 13 101 12 [1,3,11,10,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step184756 : Forces 13 101 12 [1,3,0,10,6,11,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step272664 : Forces 13 101 13 [1,3,0,10,6,0,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272665 : Forces 13 101 13 [1,3,12,10,6,0,9,8,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272666 : Forces 13 101 13 [1,3,0,10,6,12,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272667 : Forces 13 101 13 [1,3,0,10,6,0,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184757 : Forces 13 101 12 [1,3,0,10,6,0,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272665⟩, True.intro⟩, True.intro⟩, step272666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272668 : Forces 13 101 13 [1,3,0,10,6,0,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272669 : Forces 13 101 13 [1,3,12,10,6,0,9,8,0,11,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step272670 : Forces 13 101 13 [1,3,0,10,6,12,9,8,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step272671 : Forces 13 101 13 [1,3,0,10,6,0,9,8,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step184758 : Forces 13 101 12 [1,3,0,10,6,0,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272669⟩, True.intro⟩, True.intro⟩, step272670⟩, True.intro⟩, True.intro⟩, step272671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116094 : Forces 13 101 11 [1,3,0,10,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184755⟩, True.intro⟩, True.intro⟩, step184756⟩, True.intro⟩, True.intro⟩, step184757⟩, step184758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184759 : Forces 13 101 12 [1,3,0,0,6,10,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step272672 : Forces 13 101 13 [1,3,11,0,6,10,9,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step272673 : Forces 13 101 13 [1,3,11,12,6,10,9,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step359967 : Forces 13 101 14 [1,3,11,0,6,10,9,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359968 : Forces 13 101 14 [1,3,11,13,6,10,9,8,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step359969 : Forces 13 101 14 [1,3,11,0,6,10,9,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step272674 : Forces 13 101 13 [1,3,11,0,6,10,9,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step359967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272675 : Forces 13 101 13 [1,3,11,0,6,10,9,8,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184760 : Forces 13 101 12 [1,3,11,0,6,10,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272674⟩, step272675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184761 : Forces 13 101 12 [1,3,0,11,6,10,9,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184762 : Forces 13 101 12 [1,3,0,0,6,10,9,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step272676 : Forces 13 101 13 [1,3,0,0,6,10,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step272677 : Forces 13 101 13 [1,3,12,0,6,10,9,8,0,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272678 : Forces 13 101 13 [1,3,0,12,6,10,9,8,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272679 : Forces 13 101 13 [1,3,0,0,6,10,9,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step184763 : Forces 13 101 12 [1,3,0,0,6,10,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272677⟩, step272678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116095 : Forces 13 101 11 [1,3,0,0,6,10,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184760⟩, step184761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184762⟩, step184763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184764 : Forces 13 101 12 [1,3,0,0,6,0,9,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272680 : Forces 13 101 13 [1,3,11,0,6,0,9,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272681 : Forces 13 101 13 [1,3,11,12,6,0,9,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272682 : Forces 13 101 13 [1,3,11,0,6,12,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step272683 : Forces 13 101 13 [1,3,11,0,6,0,9,8,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184765 : Forces 13 101 12 [1,3,11,0,6,0,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272681⟩, True.intro⟩, step272682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184766 : Forces 13 101 12 [1,3,0,11,6,0,9,8,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184767 : Forces 13 101 12 [1,3,0,0,6,11,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step184768 : Forces 13 101 12 [1,3,0,0,6,0,9,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step116096 : Forces 13 101 11 [1,3,0,0,6,0,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184765⟩, step184766⟩, True.intro⟩, step184767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116097 : Forces 13 101 11 [1,3,0,0,6,0,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62793 : Forces 13 101 10 [1,3,0,0,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step116092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116093⟩, step116094⟩, True.intro⟩, step116095⟩, True.intro⟩, True.intro⟩, step116096⟩, step116097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116098 : Forces 13 101 11 [1,3,0,0,6,0,0,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step184769 : Forces 13 101 12 [1,3,10,0,6,0,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step184770 : Forces 13 101 12 [1,3,10,11,6,0,0,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step184771 : Forces 13 101 12 [1,3,10,0,6,11,0,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step272684 : Forces 13 101 13 [1,3,10,0,6,0,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272685 : Forces 13 101 13 [1,3,10,12,6,0,11,8,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step434581 : Forces 13 101 16 [1,3,10,0,6,12,11,8,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434582 : Forces 13 101 16 [1,3,10,15,6,12,11,8,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step434583 : Forces 13 101 16 [1,3,10,0,6,12,11,8,9,15,2,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step409500 : Forces 13 101 15 [1,3,10,0,6,12,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step434581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359970 : Forces 13 101 14 [1,3,10,0,6,12,11,8,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409500
  decide +kernel

theorem step272686 : Forces 13 101 13 [1,3,10,0,6,12,11,8,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step359970
  decide +kernel

theorem step272687 : Forces 13 101 13 [1,3,10,0,6,0,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184772 : Forces 13 101 12 [1,3,10,0,6,0,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272685⟩, True.intro⟩, step272686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184773 : Forces 13 101 12 [1,3,10,0,6,0,0,8,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116099 : Forces 13 101 11 [1,3,10,0,6,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184770⟩, True.intro⟩, step184771⟩, step184772⟩, True.intro⟩, True.intro⟩, step184773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184774 : Forces 13 101 12 [1,3,0,10,6,0,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184775 : Forces 13 101 12 [1,3,11,10,6,0,0,8,9,0,2,5] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step184776 : Forces 13 101 12 [1,3,0,10,6,11,0,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step272688 : Forces 13 101 13 [1,3,0,10,6,0,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272689 : Forces 13 101 13 [1,3,12,10,6,0,11,8,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272690 : Forces 13 101 13 [1,3,0,10,6,12,11,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272691 : Forces 13 101 13 [1,3,0,10,6,0,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184777 : Forces 13 101 12 [1,3,0,10,6,0,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272689⟩, True.intro⟩, True.intro⟩, step272690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184778 : Forces 13 101 12 [1,3,0,10,6,0,0,8,9,11,2,5] [] Required := by
  refine priced 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step116100 : Forces 13 101 11 [1,3,0,10,6,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184775⟩, True.intro⟩, True.intro⟩, step184776⟩, step184777⟩, True.intro⟩, True.intro⟩, step184778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184779 : Forces 13 101 12 [1,3,0,0,6,10,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step272692 : Forces 13 101 13 [1,3,11,0,6,10,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step272693 : Forces 13 101 13 [1,3,11,12,6,10,0,8,9,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step359971 : Forces 13 101 14 [1,3,11,0,6,10,12,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step359972 : Forces 13 101 14 [1,3,11,13,6,10,12,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step359973 : Forces 13 101 14 [1,3,11,0,6,10,12,8,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272694 : Forces 13 101 13 [1,3,11,0,6,10,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step359971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step359972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272695 : Forces 13 101 13 [1,3,11,0,6,10,0,8,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184780 : Forces 13 101 12 [1,3,11,0,6,10,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272693⟩, True.intro⟩, True.intro⟩, step272694⟩, True.intro⟩, True.intro⟩, step272695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184781 : Forces 13 101 12 [1,3,0,11,6,10,0,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272696 : Forces 13 101 13 [1,3,0,0,6,10,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step272697 : Forces 13 101 13 [1,3,12,0,6,10,11,8,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272698 : Forces 13 101 13 [1,3,0,12,6,10,11,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272699 : Forces 13 101 13 [1,3,0,0,6,10,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184782 : Forces 13 101 12 [1,3,0,0,6,10,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272697⟩, step272698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272700 : Forces 13 101 13 [1,3,0,0,6,10,0,8,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step272701 : Forces 13 101 13 [1,3,12,0,6,10,0,8,9,11,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step272702 : Forces 13 101 13 [1,3,0,12,6,10,0,8,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step272703 : Forces 13 101 13 [1,3,0,0,6,10,12,8,9,11,2,5] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step184783 : Forces 13 101 12 [1,3,0,0,6,10,0,8,9,11,2,5] [] Required := by
  refine splitGap ?_ step272700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272701⟩, step272702⟩, True.intro⟩, True.intro⟩, step272703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116101 : Forces 13 101 11 [1,3,0,0,6,10,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184780⟩, step184781⟩, True.intro⟩, True.intro⟩, step184782⟩, True.intro⟩, True.intro⟩, step184783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184784 : Forces 13 101 12 [1,3,0,0,6,0,10,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step272704 : Forces 13 101 13 [1,3,11,0,6,0,10,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step272705 : Forces 13 101 13 [1,3,11,12,6,0,10,8,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step272706 : Forces 13 101 13 [1,3,11,0,6,12,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step272707 : Forces 13 101 13 [1,3,11,0,6,0,10,8,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step184785 : Forces 13 101 12 [1,3,11,0,6,0,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step272705⟩, True.intro⟩, step272706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184786 : Forces 13 101 12 [1,3,0,11,6,0,10,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step184787 : Forces 13 101 12 [1,3,0,0,6,11,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step184788 : Forces 13 101 12 [1,3,0,0,6,0,10,8,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step116102 : Forces 13 101 11 [1,3,0,0,6,0,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184785⟩, step184786⟩, True.intro⟩, step184787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116103 : Forces 13 101 11 [1,3,0,0,6,0,0,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62794 : Forces 13 101 10 [1,3,0,0,6,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step116098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116099⟩, step116100⟩, True.intro⟩, step116101⟩, step116102⟩, True.intro⟩, True.intro⟩, step116103⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
