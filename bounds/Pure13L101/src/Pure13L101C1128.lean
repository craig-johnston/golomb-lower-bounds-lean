import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35531 : Forces 13 101 9 [1,4,7,0,3,0,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step35532 : Forces 13 101 9 [1,4,7,8,3,0,0,6,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step35533 : Forces 13 101 9 [1,4,7,0,3,8,0,6,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step75531 : Forces 13 101 10 [1,4,7,0,3,0,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step75532 : Forces 13 101 10 [1,4,7,9,3,0,8,6,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75533 : Forces 13 101 10 [1,4,7,0,3,9,8,6,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75534 : Forces 13 101 10 [1,4,7,0,3,0,8,6,9,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x32c98a48a520528e4c831468a41852082902),(1111,p 0x64a528318c),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135487 : Forces 13 101 11 [1,4,7,0,3,0,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135488 : Forces 13 101 11 [1,4,7,10,3,0,8,6,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step135489 : Forces 13 101 11 [1,4,7,0,3,10,8,6,0,9,0,2] [] Required := by
  refine priced 9998 [(263,p 0xc98b519312814938949878c41862083102),(263,p 0xc98b519292814938949878c41862083102),(263,p 0xc98b519292814938949868c41862083102),(2369,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step135490 : Forces 13 101 11 [1,4,7,0,3,0,8,6,10,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135491 : Forces 13 101 11 [1,4,7,0,3,0,8,6,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75535 : Forces 13 101 10 [1,4,7,0,3,0,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step135487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135488⟩, True.intro⟩, step135489⟩, True.intro⟩, True.intro⟩, step135490⟩, True.intro⟩, step135491⟩, True.intro⟩
  decide +kernel

theorem step75536 : Forces 13 101 10 [1,4,7,0,3,0,8,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35534 : Forces 13 101 9 [1,4,7,0,3,0,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step75531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75532⟩, True.intro⟩, step75533⟩, True.intro⟩, True.intro⟩, step75534⟩, step75535⟩, step75536⟩, True.intro⟩
  decide +kernel

theorem step35535 : Forces 13 101 9 [1,4,7,0,3,0,0,6,8,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a4154c831468c41852082902),(1,p 0xc94a5113463142108)] ?_
  decide +kernel

theorem step75537 : Forces 13 101 10 [1,4,7,0,3,0,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75538 : Forces 13 101 10 [1,4,7,9,3,0,0,6,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75539 : Forces 13 101 10 [1,4,7,0,3,9,0,6,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135492 : Forces 13 101 11 [1,4,7,0,3,0,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135493 : Forces 13 101 11 [1,4,7,10,3,0,9,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step135494 : Forces 13 101 11 [1,4,7,0,3,10,9,6,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a3262502d2714930a49488e41862083102),(2,p 0x64c5a8a94940949c68a41852082902),(8,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step135495 : Forces 13 101 11 [1,4,7,0,3,0,9,6,10,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135496 : Forces 13 101 11 [1,4,7,0,3,0,9,6,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75540 : Forces 13 101 10 [1,4,7,0,3,0,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step135492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135493⟩, True.intro⟩, step135494⟩, True.intro⟩, True.intro⟩, step135495⟩, True.intro⟩, step135496⟩, True.intro⟩
  decide +kernel

theorem step75541 : Forces 13 101 10 [1,4,7,0,3,0,0,6,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75542 : Forces 13 101 10 [1,4,7,0,3,0,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35536 : Forces 13 101 9 [1,4,7,0,3,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step75537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75538⟩, True.intro⟩, step75539⟩, step75540⟩, True.intro⟩, step75541⟩, True.intro⟩, step75542⟩, True.intro⟩
  decide +kernel

theorem step75543 : Forces 13 101 10 [1,4,7,0,3,0,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step75544 : Forces 13 101 10 [1,4,7,9,3,0,0,6,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75545 : Forces 13 101 10 [1,4,7,0,3,9,0,6,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step377822 : Forces 13 101 14 [1,4,7,0,3,0,9,6,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step377823 : Forces 13 101 14 [1,4,7,13,3,0,9,6,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step377824 : Forces 13 101 14 [1,4,7,0,3,13,9,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step418661 : Forces 13 101 15 [1,4,7,0,3,0,9,6,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418662 : Forces 13 101 15 [1,4,7,14,3,0,9,6,13,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step418663 : Forces 13 101 15 [1,4,7,0,3,14,9,6,13,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step446719 : Forces 13 101 17 [1,4,7,0,3,0,9,6,13,14,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446720 : Forces 13 101 17 [1,4,7,16,3,0,9,6,13,14,8,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step446721 : Forces 13 101 17 [1,4,7,0,3,16,9,6,13,14,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step438651 : Forces 13 101 16 [1,4,7,0,3,0,9,6,13,14,8,2] [] Required := by
  refine splitGap ?_ step446719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446720⟩, True.intro⟩, step446721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418664 : Forces 13 101 15 [1,4,7,0,3,0,9,6,13,14,8,2] [] Required := by
  refine advance 6 8 ?_ step438651
  decide +kernel

theorem step377825 : Forces 13 101 14 [1,4,7,0,3,0,9,6,13,0,8,2] [] Required := by
  refine splitGap ?_ step418661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418662⟩, True.intro⟩, step418663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418665 : Forces 13 101 15 [1,4,7,0,3,0,9,6,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step418666 : Forces 13 101 15 [1,4,7,14,3,0,9,6,0,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step418667 : Forces 13 101 15 [1,4,7,0,3,14,9,6,0,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step446722 : Forces 13 101 17 [1,4,7,0,3,0,9,6,14,13,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446723 : Forces 13 101 17 [1,4,7,16,3,0,9,6,14,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step449920 : Forces 13 101 18 [1,4,7,0,3,16,9,6,14,13,8,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449921 : Forces 13 101 18 [1,4,7,17,3,16,9,6,14,13,8,2] [] Required := by
  refine collision 2 5 8 10 27 ?_
  decide +kernel

theorem step446724 : Forces 13 101 17 [1,4,7,0,3,16,9,6,14,13,8,2] [] Required := by
  refine splitGap ?_ step449920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438652 : Forces 13 101 16 [1,4,7,0,3,0,9,6,14,13,8,2] [] Required := by
  refine splitGap ?_ step446722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446723⟩, True.intro⟩, step446724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418668 : Forces 13 101 15 [1,4,7,0,3,0,9,6,14,13,8,2] [] Required := by
  refine advance 6 8 ?_ step438652
  decide +kernel

theorem step377826 : Forces 13 101 14 [1,4,7,0,3,0,9,6,0,13,8,2] [] Required := by
  refine splitGap ?_ step418665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418666⟩, True.intro⟩, step418667⟩, True.intro⟩, True.intro⟩, step418668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304763 : Forces 13 101 13 [1,4,7,0,3,0,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step377822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377823⟩, True.intro⟩, step377824⟩, True.intro⟩, True.intro⟩, step377825⟩, step377826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212139 : Forces 13 101 12 [1,4,7,0,3,0,9,6,0,0,8,2] [] Required := by
  refine advance 0 3 ?_ step304763
  decide +kernel

theorem step135497 : Forces 13 101 11 [1,4,7,0,3,0,9,6,0,0,8,2] [] Required := by
  refine advance 1 3 ?_ step212139
  decide +kernel

theorem step75546 : Forces 13 101 10 [1,4,7,0,3,0,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135497
  decide +kernel

theorem step377827 : Forces 13 101 14 [1,4,7,0,3,0,0,6,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step377828 : Forces 13 101 14 [1,4,7,13,3,0,0,6,9,0,8,2] [] Required := by
  refine priced 10000 [(294,p 0x32629231482a99262873103186),(294,p 0x19314916a4134483143988),(294,p 0x19314916a4134483143188),(589,p 0x64a52489e398a)] ?_
  decide +kernel

theorem step377829 : Forces 13 101 14 [1,4,7,0,3,13,0,6,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step418669 : Forces 13 101 15 [1,4,7,0,3,0,13,6,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418670 : Forces 13 101 15 [1,4,7,14,3,0,13,6,9,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step418671 : Forces 13 101 15 [1,4,7,0,3,14,13,6,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step418672 : Forces 13 101 15 [1,4,7,0,3,0,13,6,9,14,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step377830 : Forces 13 101 14 [1,4,7,0,3,0,13,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step418669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418670⟩, True.intro⟩, step418671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377831 : Forces 13 101 14 [1,4,7,0,3,0,0,6,9,13,8,2] [] Required := by
  refine priced 10 [(1,p 0x1344831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step304764 : Forces 13 101 13 [1,4,7,0,3,0,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step377827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377828⟩, True.intro⟩, step377829⟩, step377830⟩, True.intro⟩, True.intro⟩, step377831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212140 : Forces 13 101 12 [1,4,7,0,3,0,0,6,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step304764
  decide +kernel

theorem step135498 : Forces 13 101 11 [1,4,7,0,3,0,0,6,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step212140
  decide +kernel

theorem step75547 : Forces 13 101 10 [1,4,7,0,3,0,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135498
  decide +kernel

theorem step75548 : Forces 13 101 10 [1,4,7,0,3,0,0,6,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step35537 : Forces 13 101 9 [1,4,7,0,3,0,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step75543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75544⟩, True.intro⟩, step75545⟩, step75546⟩, True.intro⟩, step75547⟩, step75548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15857 : Forces 13 101 8 [1,4,7,0,3,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step35531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35532⟩, True.intro⟩, step35533⟩, step35534⟩, True.intro⟩, step35535⟩, step35536⟩, step35537⟩, True.intro⟩
  decide +kernel

theorem step15858 : Forces 13 101 8 [1,4,0,7,3,0,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c989415448314418834618830c2),(667,p 0xcb2c98941544831441882c518828c2)] ?_
  decide +kernel

theorem step35538 : Forces 13 101 9 [1,4,0,0,3,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step35539 : Forces 13 101 9 [1,4,8,0,3,7,0,6,0,0,0,2] [] Required := by
  refine priced 100 [(4,p 0x65964c4a0a92730939478c41862083102),(3,p 0x65964a4a0990730839468c41852082902),(2,p 0x65954a4a0990730839468a41852082902),(21,p 0x195494a439ce)] ?_
  decide +kernel

theorem step35540 : Forces 13 101 9 [1,4,0,8,3,7,0,6,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65964c4a0a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step35541 : Forces 13 101 9 [1,4,0,0,3,7,8,6,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step75549 : Forces 13 101 10 [1,4,0,0,3,7,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step75550 : Forces 13 101 10 [1,4,9,0,3,7,0,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step75551 : Forces 13 101 10 [1,4,0,9,3,7,0,6,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step75552 : Forces 13 101 10 [1,4,0,0,3,7,9,6,8,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314918a40f2c518828c2),(834,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step75553 : Forces 13 101 10 [1,4,0,0,3,7,0,6,8,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316918b41524e612728d34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step304765 : Forces 13 101 13 [1,4,0,0,3,7,0,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step377832 : Forces 13 101 14 [1,4,12,0,3,7,0,6,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377833 : Forces 13 101 14 [1,4,12,13,3,7,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step377834 : Forces 13 101 14 [1,4,12,0,3,7,13,6,8,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step438653 : Forces 13 101 16 [1,4,12,0,3,7,0,6,8,13,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438654 : Forces 13 101 16 [1,4,12,15,3,7,0,6,8,13,9,2] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step438655 : Forces 13 101 16 [1,4,12,0,3,7,15,6,8,13,9,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step418673 : Forces 13 101 15 [1,4,12,0,3,7,0,6,8,13,9,2] [] Required := by
  refine splitGap ?_ step438653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438654⟩, True.intro⟩, True.intro⟩, step438655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377835 : Forces 13 101 14 [1,4,12,0,3,7,0,6,8,13,9,2] [] Required := by
  refine advance 7 9 ?_ step418673
  decide +kernel

theorem step304766 : Forces 13 101 13 [1,4,12,0,3,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step377832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377833⟩, True.intro⟩, True.intro⟩, step377834⟩, True.intro⟩, True.intro⟩, step377835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304767 : Forces 13 101 13 [1,4,0,12,3,7,0,6,8,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step304768 : Forces 13 101 13 [1,4,0,0,3,7,12,6,8,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step377836 : Forces 13 101 14 [1,4,0,0,3,7,0,6,8,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step438656 : Forces 13 101 16 [1,4,13,0,3,7,0,6,8,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438657 : Forces 13 101 16 [1,4,13,15,3,7,0,6,8,12,9,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step438658 : Forces 13 101 16 [1,4,13,0,3,7,15,6,8,12,9,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step418674 : Forces 13 101 15 [1,4,13,0,3,7,0,6,8,12,9,2] [] Required := by
  refine splitGap ?_ step438656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438657⟩, True.intro⟩, True.intro⟩, step438658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377837 : Forces 13 101 14 [1,4,13,0,3,7,0,6,8,12,9,2] [] Required := by
  refine advance 7 9 ?_ step418674
  decide +kernel

theorem step377838 : Forces 13 101 14 [1,4,0,13,3,7,0,6,8,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step377839 : Forces 13 101 14 [1,4,0,0,3,7,13,6,8,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step304769 : Forces 13 101 13 [1,4,0,0,3,7,0,6,8,12,9,2] [] Required := by
  refine splitGap ?_ step377836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377837⟩, step377838⟩, True.intro⟩, True.intro⟩, step377839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212141 : Forces 13 101 12 [1,4,0,0,3,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step304765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304766⟩, step304767⟩, True.intro⟩, True.intro⟩, step304768⟩, True.intro⟩, True.intro⟩, step304769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135499 : Forces 13 101 11 [1,4,0,0,3,7,0,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step212141
  decide +kernel

theorem step75554 : Forces 13 101 10 [1,4,0,0,3,7,0,6,8,0,9,2] [] Required := by
  refine advance 4 6 ?_ step135499
  decide +kernel

theorem step35542 : Forces 13 101 9 [1,4,0,0,3,7,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step75549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75550⟩, step75551⟩, True.intro⟩, True.intro⟩, step75552⟩, True.intro⟩, True.intro⟩, step75553⟩, step75554⟩, True.intro⟩
  decide +kernel

theorem step75555 : Forces 13 101 10 [1,4,0,0,3,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212142 : Forces 13 101 12 [1,4,9,0,3,7,0,6,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step212143 : Forces 13 101 12 [1,4,9,11,3,7,0,6,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212144 : Forces 13 101 12 [1,4,9,0,3,7,11,6,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step212145 : Forces 13 101 12 [1,4,9,0,3,7,0,6,11,8,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step212146 : Forces 13 101 12 [1,4,9,0,3,7,0,6,0,8,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step135500 : Forces 13 101 11 [1,4,9,0,3,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step212142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212143⟩, True.intro⟩, True.intro⟩, step212144⟩, True.intro⟩, step212145⟩, True.intro⟩, step212146⟩, True.intro⟩
  decide +kernel

theorem step75556 : Forces 13 101 10 [1,4,9,0,3,7,0,6,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step135500
  decide +kernel

theorem step75557 : Forces 13 101 10 [1,4,0,9,3,7,0,6,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step75558 : Forces 13 101 10 [1,4,0,0,3,7,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(296,p 0x3262d464c4a0624e292614929344718838c2),(142,p 0x3262d464c4a0624e29261492912c518828c2),(1289,p 0x64c5a8992940b1c318818c2),(116,p 0x3262d425291618c6)] ?_
  decide +kernel

theorem step75559 : Forces 13 101 10 [1,4,0,0,3,7,0,6,9,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316918b41524e612728d34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step304770 : Forces 13 101 13 [1,4,0,0,3,7,0,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step304771 : Forces 13 101 13 [1,4,12,0,3,7,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304772 : Forces 13 101 13 [1,4,0,12,3,7,0,6,0,8,9,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step304773 : Forces 13 101 13 [1,4,0,0,3,7,12,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377840 : Forces 13 101 14 [1,4,0,0,3,7,0,6,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377841 : Forces 13 101 14 [1,4,13,0,3,7,0,6,12,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377842 : Forces 13 101 14 [1,4,0,13,3,7,0,6,12,8,9,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step377843 : Forces 13 101 14 [1,4,0,0,3,7,13,6,12,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304774 : Forces 13 101 13 [1,4,0,0,3,7,0,6,12,8,9,2] [] Required := by
  refine splitGap ?_ step377840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377841⟩, step377842⟩, True.intro⟩, True.intro⟩, step377843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212147 : Forces 13 101 12 [1,4,0,0,3,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step304770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304771⟩, step304772⟩, True.intro⟩, True.intro⟩, step304773⟩, True.intro⟩, step304774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135501 : Forces 13 101 11 [1,4,0,0,3,7,0,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step212147
  decide +kernel

theorem step75560 : Forces 13 101 10 [1,4,0,0,3,7,0,6,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step135501
  decide +kernel

theorem step35543 : Forces 13 101 9 [1,4,0,0,3,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step75555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75556⟩, step75557⟩, True.intro⟩, True.intro⟩, step75558⟩, True.intro⟩, step75559⟩, True.intro⟩, step75560⟩, True.intro⟩
  decide +kernel

theorem step35544 : Forces 13 101 9 [1,4,0,0,3,7,0,6,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15859 : Forces 13 101 8 [1,4,0,0,3,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step35538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35539⟩, step35540⟩, True.intro⟩, True.intro⟩, step35541⟩, True.intro⟩, step35542⟩, step35543⟩, step35544⟩, True.intro⟩
  decide +kernel

theorem step35545 : Forces 13 101 9 [1,4,0,0,3,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step35546 : Forces 13 101 9 [1,4,8,0,3,0,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35547 : Forces 13 101 9 [1,4,0,8,3,0,7,6,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step35548 : Forces 13 101 9 [1,4,0,0,3,8,7,6,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step35549 : Forces 13 101 9 [1,4,0,0,3,0,7,6,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step75561 : Forces 13 101 10 [1,4,0,0,3,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75562 : Forces 13 101 10 [1,4,9,0,3,0,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step75563 : Forces 13 101 10 [1,4,0,9,3,0,7,6,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75564 : Forces 13 101 10 [1,4,0,0,3,9,7,6,0,8,0,2] [] Required := by
  refine priced 10000 [(296,p 0x3262d464c4a0624e292614929344718838c2),(142,p 0x3262d464c4a0624e29261492912c518828c2),(1289,p 0x64c5a8992940b1c318818c2),(116,p 0x3262d425291618c6)] ?_
  decide +kernel

theorem step75565 : Forces 13 101 10 [1,4,0,0,3,0,7,6,9,8,0,2] [] Required := by
  refine priced 10002 [(75,p 0x19316a18b48c5a0990628f34518828c2),(373,p 0x19316a18b48c5a0990628f2c518828c2),(74,p 0x19316a18b48c5a0890628f2c518828c2),(299,p 0x19316a18b48c5a0890628d2c518828c2),(75,p 0xc98b50c5a4890628d2c518818c2),(149,p 0x64c5a878e628d1c318818c2),(373,p 0x64c5a878e628b1c318818c2),(149,p 0x64c5a878c628b1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135502 : Forces 13 101 11 [1,4,0,0,3,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304775 : Forces 13 101 13 [1,4,10,0,3,0,7,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304776 : Forces 13 101 13 [1,4,10,12,3,0,7,6,0,8,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step304777 : Forces 13 101 13 [1,4,10,0,3,12,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304778 : Forces 13 101 13 [1,4,10,0,3,0,7,6,12,8,9,2] [] Required := by
  refine priced 10 [(1,p 0x4c931468a41852082902),(1,p 0x63182108)] ?_
  decide +kernel

theorem step212148 : Forces 13 101 12 [1,4,10,0,3,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step304775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304776⟩, True.intro⟩, step304777⟩, True.intro⟩, True.intro⟩, step304778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135503 : Forces 13 101 11 [1,4,10,0,3,0,7,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step212148
  decide +kernel

theorem step135504 : Forces 13 101 11 [1,4,0,10,3,0,7,6,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step135505 : Forces 13 101 11 [1,4,0,0,3,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step135506 : Forces 13 101 11 [1,4,0,0,3,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step75566 : Forces 13 101 10 [1,4,0,0,3,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step135502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135503⟩, step135504⟩, True.intro⟩, step135505⟩, True.intro⟩, True.intro⟩, step135506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35550 : Forces 13 101 9 [1,4,0,0,3,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step75561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75562⟩, step75563⟩, True.intro⟩, step75564⟩, True.intro⟩, True.intro⟩, step75565⟩, True.intro⟩, step75566⟩, True.intro⟩
  decide +kernel

theorem step75567 : Forces 13 101 10 [1,4,0,0,3,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75568 : Forces 13 101 10 [1,4,9,0,3,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step212149 : Forces 13 101 12 [1,4,0,9,3,0,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212150 : Forces 13 101 12 [1,4,11,9,3,0,7,6,0,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x195c94a04a4e4473143188),(1,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step212151 : Forces 13 101 12 [1,4,0,9,3,11,7,6,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step212152 : Forces 13 101 12 [1,4,0,9,3,0,7,6,11,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step418675 : Forces 13 101 15 [1,4,0,9,3,0,7,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418676 : Forces 13 101 15 [1,4,14,9,3,0,7,6,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418677 : Forces 13 101 15 [1,4,0,9,3,14,7,6,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step418678 : Forces 13 101 15 [1,4,0,9,3,0,7,6,14,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step377844 : Forces 13 101 14 [1,4,0,9,3,0,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step418675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418676⟩, True.intro⟩, True.intro⟩, step418677⟩, True.intro⟩, True.intro⟩, step418678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304779 : Forces 13 101 13 [1,4,0,9,3,0,7,6,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step377844
  decide +kernel

theorem step212153 : Forces 13 101 12 [1,4,0,9,3,0,7,6,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step304779
  decide +kernel

theorem step135507 : Forces 13 101 11 [1,4,0,9,3,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step212149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212150⟩, True.intro⟩, True.intro⟩, step212151⟩, True.intro⟩, True.intro⟩, step212152⟩, step212153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75569 : Forces 13 101 10 [1,4,0,9,3,0,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135507
  decide +kernel

theorem step75570 : Forces 13 101 10 [1,4,0,0,3,9,7,6,0,0,8,2] [] Required := by
  refine priced 10006 [(323,p 0x1964c4a0624e292614929344718838c2),(645,p 0x655252812938d1c318818c2),(967,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212154 : Forces 13 101 12 [1,4,0,0,3,0,7,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212155 : Forces 13 101 12 [1,4,11,0,3,0,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step212156 : Forces 13 101 12 [1,4,0,11,3,0,7,6,9,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step212157 : Forces 13 101 12 [1,4,0,0,3,11,7,6,9,0,8,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314814a39134518828c2),(833,p 0xc94a48b1c318818c2),(417,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step212158 : Forces 13 101 12 [1,4,0,0,3,0,7,6,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135508 : Forces 13 101 11 [1,4,0,0,3,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step212154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212155⟩, step212156⟩, True.intro⟩, step212157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75571 : Forces 13 101 10 [1,4,0,0,3,0,7,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135508
  decide +kernel

theorem step212159 : Forces 13 101 12 [1,4,0,0,3,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304780 : Forces 13 101 13 [1,4,11,0,3,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304781 : Forces 13 101 13 [1,4,11,12,3,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304782 : Forces 13 101 13 [1,4,11,0,3,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step418679 : Forces 13 101 15 [1,4,11,0,3,0,7,6,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step418680 : Forces 13 101 15 [1,4,11,14,3,0,7,6,12,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step418681 : Forces 13 101 15 [1,4,11,0,3,14,7,6,12,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step377845 : Forces 13 101 14 [1,4,11,0,3,0,7,6,12,9,8,2] [] Required := by
  refine splitGap ?_ step418679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418680⟩, True.intro⟩, step418681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304783 : Forces 13 101 13 [1,4,11,0,3,0,7,6,12,9,8,2] [] Required := by
  refine advance 6 8 ?_ step377845
  decide +kernel

theorem step212160 : Forces 13 101 12 [1,4,11,0,3,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step304780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304781⟩, True.intro⟩, step304782⟩, True.intro⟩, True.intro⟩, step304783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304784 : Forces 13 101 13 [1,4,0,11,3,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304785 : Forces 13 101 13 [1,4,12,11,3,0,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304786 : Forces 13 101 13 [1,4,0,11,3,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304787 : Forces 13 101 13 [1,4,0,11,3,0,7,6,12,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212161 : Forces 13 101 12 [1,4,0,11,3,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step304784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304785⟩, True.intro⟩, True.intro⟩, step304786⟩, True.intro⟩, True.intro⟩, step304787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304788 : Forces 13 101 13 [1,4,0,0,3,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step304789 : Forces 13 101 13 [1,4,12,0,3,11,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step446725 : Forces 13 101 17 [1,4,0,12,3,11,7,6,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446726 : Forces 13 101 17 [1,4,16,12,3,11,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step446727 : Forces 13 101 17 [1,4,0,12,3,11,7,6,16,9,8,2] [] Required := by
  refine collision 3 7 8 11 33 ?_
  decide +kernel

theorem step438659 : Forces 13 101 16 [1,4,0,12,3,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step446725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418682 : Forces 13 101 15 [1,4,0,12,3,11,7,6,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step438659
  decide +kernel

theorem step377846 : Forces 13 101 14 [1,4,0,12,3,11,7,6,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step418682
  decide +kernel

theorem step304790 : Forces 13 101 13 [1,4,0,12,3,11,7,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step377846
  decide +kernel

theorem step304791 : Forces 13 101 13 [1,4,0,0,3,11,7,6,12,9,8,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step212162 : Forces 13 101 12 [1,4,0,0,3,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step304788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304789⟩, step304790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212163 : Forces 13 101 12 [1,4,0,0,3,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135509 : Forces 13 101 11 [1,4,0,0,3,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step212159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212160⟩, step212161⟩, True.intro⟩, step212162⟩, True.intro⟩, True.intro⟩, step212163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75572 : Forces 13 101 10 [1,4,0,0,3,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step135509
  decide +kernel

theorem step35551 : Forces 13 101 9 [1,4,0,0,3,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step75567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75568⟩, step75569⟩, True.intro⟩, step75570⟩, True.intro⟩, True.intro⟩, step75571⟩, step75572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15860 : Forces 13 101 8 [1,4,0,0,3,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step35545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35546⟩, step35547⟩, True.intro⟩, step35548⟩, True.intro⟩, True.intro⟩, step35549⟩, step35550⟩, step35551⟩, True.intro⟩
  decide +kernel

end Pure13L101
