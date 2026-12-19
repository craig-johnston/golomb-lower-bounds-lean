import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15832 : Forces 13 101 8 [1,4,6,0,3,0,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196596534c831478a41852082902),(1,p 0x196594d344731468841842082102),(1,p 0x196534d13c63142908)] ?_
  decide +kernel

theorem step15833 : Forces 13 101 8 [1,4,6,7,3,0,0,0,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 10 ?_
  decide +kernel

theorem step15834 : Forces 13 101 8 [1,4,6,0,3,7,0,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step35433 : Forces 13 101 9 [1,4,6,0,3,0,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step35434 : Forces 13 101 9 [1,4,6,8,3,0,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35435 : Forces 13 101 9 [1,4,6,0,3,8,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step35436 : Forces 13 101 9 [1,4,6,0,3,0,7,8,0,0,0,2] [] Required := by
  refine priced 10000 [(741,p 0x65964a4a0524e44831468a41852082902),(370,p 0x6595ca4a04a4e44831468a41852082902),(370,p 0x65525291a318a),(1482,p 0x195494a4318c)] ?_
  decide +kernel

theorem step75379 : Forces 13 101 10 [1,4,6,0,3,0,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75380 : Forces 13 101 10 [1,4,6,9,3,0,7,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75381 : Forces 13 101 10 [1,4,6,0,3,9,7,0,8,0,0,2] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(1429,p 0x64a5284210),(714,p 0x5ca5284210),(1429,p 0x2e5294)] ?_
  decide +kernel

theorem step75382 : Forces 13 101 10 [1,4,6,0,3,0,7,9,8,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x32c98a48a520528e4c831468a41852082902),(556,p 0x19294a1a318a),(555,p 0x325294),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step304501 : Forces 13 101 13 [1,4,6,0,3,0,7,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step304502 : Forces 13 101 13 [1,4,6,12,3,0,7,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step377601 : Forces 13 101 14 [1,4,6,0,3,12,7,0,8,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step377602 : Forces 13 101 14 [1,4,6,13,3,12,7,0,8,9,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step377603 : Forces 13 101 14 [1,4,6,0,3,12,7,13,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step377604 : Forces 13 101 14 [1,4,6,0,3,12,7,0,8,9,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step304503 : Forces 13 101 13 [1,4,6,0,3,12,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step377601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377603⟩, True.intro⟩, True.intro⟩, step377604⟩, True.intro⟩
  decide +kernel

theorem step304504 : Forces 13 101 13 [1,4,6,0,3,0,7,12,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377605 : Forces 13 101 14 [1,4,6,0,3,0,7,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step377606 : Forces 13 101 14 [1,4,6,13,3,0,7,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step377607 : Forces 13 101 14 [1,4,6,0,3,13,7,0,8,9,12,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step377608 : Forces 13 101 14 [1,4,6,0,3,0,7,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step304505 : Forces 13 101 13 [1,4,6,0,3,0,7,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step377605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377606⟩, True.intro⟩, step377607⟩, True.intro⟩, step377608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211910 : Forces 13 101 12 [1,4,6,0,3,0,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step304501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304502⟩, True.intro⟩, step304503⟩, True.intro⟩, step304504⟩, True.intro⟩, True.intro⟩, step304505⟩, True.intro⟩
  decide +kernel

theorem step135295 : Forces 13 101 11 [1,4,6,0,3,0,7,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step211910
  decide +kernel

theorem step75383 : Forces 13 101 10 [1,4,6,0,3,0,7,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step135295
  decide +kernel

theorem step75384 : Forces 13 101 10 [1,4,6,0,3,0,7,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35437 : Forces 13 101 9 [1,4,6,0,3,0,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step75379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75380⟩, True.intro⟩, step75381⟩, True.intro⟩, step75382⟩, True.intro⟩, step75383⟩, step75384⟩, True.intro⟩
  decide +kernel

theorem step75385 : Forces 13 101 10 [1,4,6,0,3,0,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75386 : Forces 13 101 10 [1,4,6,9,3,0,7,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75387 : Forces 13 101 10 [1,4,6,0,3,9,7,0,0,8,0,2] [] Required := by
  refine priced 10004 [(541,p 0x3262d4655290712830841478e41862083102),(810,p 0x3262d45512107162106),(3514,p 0x2d6b264210)] ?_
  decide +kernel

theorem step304506 : Forces 13 101 13 [1,4,6,0,3,0,7,9,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step304507 : Forces 13 101 13 [1,4,6,12,3,0,7,9,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step304508 : Forces 13 101 13 [1,4,6,0,3,12,7,9,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c68a41852082902),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step304509 : Forces 13 101 13 [1,4,6,0,3,0,7,9,12,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377609 : Forces 13 101 14 [1,4,6,0,3,0,7,9,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step377610 : Forces 13 101 14 [1,4,6,13,3,0,7,9,0,8,12,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step377611 : Forces 13 101 14 [1,4,6,0,3,13,7,9,0,8,12,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step377612 : Forces 13 101 14 [1,4,6,0,3,0,7,9,13,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step304510 : Forces 13 101 13 [1,4,6,0,3,0,7,9,0,8,12,2] [] Required := by
  refine splitGap ?_ step377609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377610⟩, True.intro⟩, step377611⟩, True.intro⟩, True.intro⟩, step377612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211911 : Forces 13 101 12 [1,4,6,0,3,0,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step304506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304507⟩, True.intro⟩, step304508⟩, True.intro⟩, True.intro⟩, step304509⟩, True.intro⟩, step304510⟩, True.intro⟩
  decide +kernel

theorem step135296 : Forces 13 101 11 [1,4,6,0,3,0,7,9,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step211911
  decide +kernel

theorem step75388 : Forces 13 101 10 [1,4,6,0,3,0,7,9,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step135296
  decide +kernel

theorem step304511 : Forces 13 101 13 [1,4,6,0,3,0,7,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step304512 : Forces 13 101 13 [1,4,6,12,3,0,7,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step377613 : Forces 13 101 14 [1,4,6,0,3,12,7,0,9,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step377614 : Forces 13 101 14 [1,4,6,13,3,12,7,0,9,8,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step377615 : Forces 13 101 14 [1,4,6,0,3,12,7,13,9,8,0,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step377616 : Forces 13 101 14 [1,4,6,0,3,12,7,0,9,8,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step304513 : Forces 13 101 13 [1,4,6,0,3,12,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step377613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377615⟩, True.intro⟩, True.intro⟩, step377616⟩, True.intro⟩
  decide +kernel

theorem step304514 : Forces 13 101 13 [1,4,6,0,3,0,7,12,9,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377617 : Forces 13 101 14 [1,4,6,0,3,0,7,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step377618 : Forces 13 101 14 [1,4,6,13,3,0,7,0,9,8,12,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step377619 : Forces 13 101 14 [1,4,6,0,3,13,7,0,9,8,12,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step377620 : Forces 13 101 14 [1,4,6,0,3,0,7,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step304515 : Forces 13 101 13 [1,4,6,0,3,0,7,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step377617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377618⟩, True.intro⟩, step377619⟩, True.intro⟩, step377620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211912 : Forces 13 101 12 [1,4,6,0,3,0,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step304511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304512⟩, True.intro⟩, step304513⟩, True.intro⟩, step304514⟩, True.intro⟩, True.intro⟩, step304515⟩, True.intro⟩
  decide +kernel

theorem step135297 : Forces 13 101 11 [1,4,6,0,3,0,7,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step211912
  decide +kernel

theorem step75389 : Forces 13 101 10 [1,4,6,0,3,0,7,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step135297
  decide +kernel

theorem step75390 : Forces 13 101 10 [1,4,6,0,3,0,7,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35438 : Forces 13 101 9 [1,4,6,0,3,0,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step75385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75386⟩, True.intro⟩, step75387⟩, True.intro⟩, step75388⟩, step75389⟩, True.intro⟩, step75390⟩, True.intro⟩
  decide +kernel

theorem step35439 : Forces 13 101 9 [1,4,6,0,3,0,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15835 : Forces 13 101 8 [1,4,6,0,3,0,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35434⟩, True.intro⟩, step35435⟩, True.intro⟩, step35436⟩, step35437⟩, step35438⟩, step35439⟩, True.intro⟩
  decide +kernel

theorem step35440 : Forces 13 101 9 [1,4,6,0,3,0,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step35441 : Forces 13 101 9 [1,4,6,8,3,0,0,7,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35442 : Forces 13 101 9 [1,4,6,0,3,8,0,7,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step35443 : Forces 13 101 9 [1,4,6,0,3,0,8,7,0,0,0,2] [] Required := by
  refine priced 10000 [(741,p 0x65964a4a0524e44831468a41852082902),(370,p 0x6595ca4a04a4e44831468a41852082902),(370,p 0x65525291a318a),(1482,p 0x195494a4318c)] ?_
  decide +kernel

theorem step35444 : Forces 13 101 9 [1,4,6,0,3,0,0,7,8,0,0,2] [] Required := by
  refine priced 9998 [(408,p 0x659314918a4154c931468c41852082902),(204,p 0x659314916a41544831468c41852082902),(204,p 0x659314914a41344831468c41852082902),(204,p 0x659314914a41344831468a41852082902),(1225,p 0x19294a1e318c),(204,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step75391 : Forces 13 101 10 [1,4,6,0,3,0,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75392 : Forces 13 101 10 [1,4,6,9,3,0,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step75393 : Forces 13 101 10 [1,4,6,0,3,9,0,7,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92730839468c41852082902),(1,p 0x3262d454a4a0990730839468c41852082902),(4,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step304516 : Forces 13 101 13 [1,4,6,0,3,0,9,7,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step304517 : Forces 13 101 13 [1,4,6,12,3,0,9,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step304518 : Forces 13 101 13 [1,4,6,0,3,12,9,7,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c68a41852082902),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step304519 : Forces 13 101 13 [1,4,6,0,3,0,9,7,12,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377621 : Forces 13 101 14 [1,4,6,0,3,0,9,7,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step377622 : Forces 13 101 14 [1,4,6,13,3,0,9,7,0,8,12,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step377623 : Forces 13 101 14 [1,4,6,0,3,13,9,7,0,8,12,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step377624 : Forces 13 101 14 [1,4,6,0,3,0,9,7,13,8,12,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step304520 : Forces 13 101 13 [1,4,6,0,3,0,9,7,0,8,12,2] [] Required := by
  refine splitGap ?_ step377621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377622⟩, True.intro⟩, step377623⟩, True.intro⟩, True.intro⟩, step377624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211913 : Forces 13 101 12 [1,4,6,0,3,0,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step304516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304517⟩, True.intro⟩, step304518⟩, True.intro⟩, True.intro⟩, step304519⟩, True.intro⟩, step304520⟩, True.intro⟩
  decide +kernel

theorem step135298 : Forces 13 101 11 [1,4,6,0,3,0,9,7,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step211913
  decide +kernel

theorem step75394 : Forces 13 101 10 [1,4,6,0,3,0,9,7,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step135298
  decide +kernel

theorem step75395 : Forces 13 101 10 [1,4,6,0,3,0,0,7,9,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75396 : Forces 13 101 10 [1,4,6,0,3,0,0,7,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35445 : Forces 13 101 9 [1,4,6,0,3,0,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step75391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75392⟩, True.intro⟩, step75393⟩, step75394⟩, True.intro⟩, step75395⟩, True.intro⟩, step75396⟩, True.intro⟩
  decide +kernel

theorem step35446 : Forces 13 101 9 [1,4,6,0,3,0,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15836 : Forces 13 101 8 [1,4,6,0,3,0,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step35440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35441⟩, True.intro⟩, step35442⟩, step35443⟩, True.intro⟩, step35444⟩, step35445⟩, step35446⟩, True.intro⟩
  decide +kernel

theorem step35447 : Forces 13 101 9 [1,4,6,0,3,0,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step35448 : Forces 13 101 9 [1,4,6,8,3,0,0,0,7,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35449 : Forces 13 101 9 [1,4,6,0,3,8,0,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step75397 : Forces 13 101 10 [1,4,6,0,3,0,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75398 : Forces 13 101 10 [1,4,6,9,3,0,8,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75399 : Forces 13 101 10 [1,4,6,0,3,9,8,0,7,0,0,2] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(1429,p 0x64a5284210),(714,p 0x5ca5284210),(1429,p 0x2e5294)] ?_
  decide +kernel

theorem step75400 : Forces 13 101 10 [1,4,6,0,3,0,8,9,7,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x32c98a48a520528e4c831468a41852082902),(556,p 0x19294a1a318a),(555,p 0x325294),(1111,p 0x5ad6)] ?_
  decide +kernel

theorem step304521 : Forces 13 101 13 [1,4,6,0,3,0,8,0,7,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step304522 : Forces 13 101 13 [1,4,6,12,3,0,8,0,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step304523 : Forces 13 101 13 [1,4,6,0,3,12,8,0,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b495290710830841468a41852082902),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step304524 : Forces 13 101 13 [1,4,6,0,3,0,8,12,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377625 : Forces 13 101 14 [1,4,6,0,3,0,8,0,7,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step377626 : Forces 13 101 14 [1,4,6,13,3,0,8,0,7,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step377627 : Forces 13 101 14 [1,4,6,0,3,13,8,0,7,9,12,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step377628 : Forces 13 101 14 [1,4,6,0,3,0,8,13,7,9,12,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step304525 : Forces 13 101 13 [1,4,6,0,3,0,8,0,7,9,12,2] [] Required := by
  refine splitGap ?_ step377625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377626⟩, True.intro⟩, step377627⟩, True.intro⟩, step377628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211914 : Forces 13 101 12 [1,4,6,0,3,0,8,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step304521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304522⟩, True.intro⟩, step304523⟩, True.intro⟩, step304524⟩, True.intro⟩, True.intro⟩, step304525⟩, True.intro⟩
  decide +kernel

theorem step135299 : Forces 13 101 11 [1,4,6,0,3,0,8,0,7,9,0,2] [] Required := by
  refine advance 0 3 ?_ step211914
  decide +kernel

theorem step75401 : Forces 13 101 10 [1,4,6,0,3,0,8,0,7,9,0,2] [] Required := by
  refine advance 1 3 ?_ step135299
  decide +kernel

theorem step75402 : Forces 13 101 10 [1,4,6,0,3,0,8,0,7,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35450 : Forces 13 101 9 [1,4,6,0,3,0,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step75397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75398⟩, True.intro⟩, step75399⟩, True.intro⟩, step75400⟩, True.intro⟩, step75401⟩, step75402⟩, True.intro⟩
  decide +kernel

theorem step35451 : Forces 13 101 9 [1,4,6,0,3,0,0,8,7,0,0,2] [] Required := by
  refine priced 9998 [(408,p 0x659314918a4154c931468c41852082902),(204,p 0x659314916a41544831468c41852082902),(204,p 0x659314914a41344831468c41852082902),(204,p 0x659314914a41344831468a41852082902),(1225,p 0x19294a1e318c),(204,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step35452 : Forces 13 101 9 [1,4,6,0,3,0,0,0,7,8,0,2] [] Required := by
  refine priced 9999 [(909,p 0x64c5a862d255544831468a41852082902),(227,p 0x64c5a862d25533c731458a41852082902),(1364,p 0x316b2279a318a),(227,p 0x316b2239ce)] ?_
  decide +kernel

theorem step35453 : Forces 13 101 9 [1,4,6,0,3,0,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15837 : Forces 13 101 8 [1,4,6,0,3,0,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step35447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35448⟩, True.intro⟩, step35449⟩, step35450⟩, step35451⟩, True.intro⟩, step35452⟩, step35453⟩, True.intro⟩
  decide +kernel

theorem step35454 : Forces 13 101 9 [1,4,6,0,3,0,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step35455 : Forces 13 101 9 [1,4,6,8,3,0,0,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35456 : Forces 13 101 9 [1,4,6,0,3,8,0,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step75403 : Forces 13 101 10 [1,4,6,0,3,0,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75404 : Forces 13 101 10 [1,4,6,9,3,0,8,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75405 : Forces 13 101 10 [1,4,6,0,3,9,8,0,0,7,0,2] [] Required := by
  refine priced 10004 [(541,p 0x3262d4655290712830841478e41862083102),(810,p 0x3262d45512107162106),(3514,p 0x2d6b264210)] ?_
  decide +kernel

theorem step304526 : Forces 13 101 13 [1,4,6,0,3,0,8,9,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step304527 : Forces 13 101 13 [1,4,6,12,3,0,8,9,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step377629 : Forces 13 101 14 [1,4,6,0,3,12,8,9,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step377630 : Forces 13 101 14 [1,4,6,13,3,12,8,9,0,7,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step377631 : Forces 13 101 14 [1,4,6,0,3,12,8,9,13,7,0,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step377632 : Forces 13 101 14 [1,4,6,0,3,12,8,9,0,7,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step304528 : Forces 13 101 13 [1,4,6,0,3,12,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step377629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377631⟩, True.intro⟩, step377632⟩, True.intro⟩
  decide +kernel

theorem step304529 : Forces 13 101 13 [1,4,6,0,3,0,8,9,12,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377633 : Forces 13 101 14 [1,4,6,0,3,0,8,9,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step377634 : Forces 13 101 14 [1,4,6,13,3,0,8,9,0,7,12,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step377635 : Forces 13 101 14 [1,4,6,0,3,13,8,9,0,7,12,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step377636 : Forces 13 101 14 [1,4,6,0,3,0,8,9,13,7,12,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step304530 : Forces 13 101 13 [1,4,6,0,3,0,8,9,0,7,12,2] [] Required := by
  refine splitGap ?_ step377633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377634⟩, True.intro⟩, step377635⟩, True.intro⟩, True.intro⟩, step377636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211915 : Forces 13 101 12 [1,4,6,0,3,0,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step304526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304527⟩, True.intro⟩, step304528⟩, True.intro⟩, True.intro⟩, step304529⟩, True.intro⟩, step304530⟩, True.intro⟩
  decide +kernel

theorem step135300 : Forces 13 101 11 [1,4,6,0,3,0,8,9,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step211915
  decide +kernel

theorem step75406 : Forces 13 101 10 [1,4,6,0,3,0,8,9,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step135300
  decide +kernel

theorem step304531 : Forces 13 101 13 [1,4,6,0,3,0,8,0,9,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step304532 : Forces 13 101 13 [1,4,6,12,3,0,8,0,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step304533 : Forces 13 101 13 [1,4,6,0,3,12,8,0,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b495290710830841468a41852082902),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step304534 : Forces 13 101 13 [1,4,6,0,3,0,8,12,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377637 : Forces 13 101 14 [1,4,6,0,3,0,8,0,9,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step377638 : Forces 13 101 14 [1,4,6,13,3,0,8,0,9,7,12,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step377639 : Forces 13 101 14 [1,4,6,0,3,13,8,0,9,7,12,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step377640 : Forces 13 101 14 [1,4,6,0,3,0,8,13,9,7,12,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step304535 : Forces 13 101 13 [1,4,6,0,3,0,8,0,9,7,12,2] [] Required := by
  refine splitGap ?_ step377637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377638⟩, True.intro⟩, step377639⟩, True.intro⟩, step377640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211916 : Forces 13 101 12 [1,4,6,0,3,0,8,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step304531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304532⟩, True.intro⟩, step304533⟩, True.intro⟩, step304534⟩, True.intro⟩, True.intro⟩, step304535⟩, True.intro⟩
  decide +kernel

theorem step135301 : Forces 13 101 11 [1,4,6,0,3,0,8,0,9,7,0,2] [] Required := by
  refine advance 0 3 ?_ step211916
  decide +kernel

theorem step75407 : Forces 13 101 10 [1,4,6,0,3,0,8,0,9,7,0,2] [] Required := by
  refine advance 1 3 ?_ step135301
  decide +kernel

theorem step75408 : Forces 13 101 10 [1,4,6,0,3,0,8,0,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35457 : Forces 13 101 9 [1,4,6,0,3,0,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step75403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75404⟩, True.intro⟩, step75405⟩, True.intro⟩, step75406⟩, step75407⟩, True.intro⟩, step75408⟩, True.intro⟩
  decide +kernel

theorem step75409 : Forces 13 101 10 [1,4,6,0,3,0,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75410 : Forces 13 101 10 [1,4,6,9,3,0,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step75411 : Forces 13 101 10 [1,4,6,0,3,9,0,8,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92730839468c41852082902),(1,p 0x3262d454a4a0990730839468c41852082902),(4,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step304536 : Forces 13 101 13 [1,4,6,0,3,0,9,8,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step304537 : Forces 13 101 13 [1,4,6,12,3,0,9,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step377641 : Forces 13 101 14 [1,4,6,0,3,12,9,8,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step377642 : Forces 13 101 14 [1,4,6,13,3,12,9,8,0,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step377643 : Forces 13 101 14 [1,4,6,0,3,12,9,8,13,7,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step377644 : Forces 13 101 14 [1,4,6,0,3,12,9,8,0,7,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step304538 : Forces 13 101 13 [1,4,6,0,3,12,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step377641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377643⟩, True.intro⟩, step377644⟩, True.intro⟩
  decide +kernel

theorem step304539 : Forces 13 101 13 [1,4,6,0,3,0,9,8,12,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d244831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step377645 : Forces 13 101 14 [1,4,6,0,3,0,9,8,0,7,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step377646 : Forces 13 101 14 [1,4,6,13,3,0,9,8,0,7,12,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step438613 : Forces 13 101 16 [1,4,6,0,3,13,9,8,0,7,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step438614 : Forces 13 101 16 [1,4,6,15,3,13,9,8,0,7,12,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step438615 : Forces 13 101 16 [1,4,6,0,3,13,9,8,15,7,12,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step418539 : Forces 13 101 15 [1,4,6,0,3,13,9,8,0,7,12,2] [] Required := by
  refine splitGap ?_ step438613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377647 : Forces 13 101 14 [1,4,6,0,3,13,9,8,0,7,12,2] [] Required := by
  refine advance 10 12 ?_ step418539
  decide +kernel

theorem step377648 : Forces 13 101 14 [1,4,6,0,3,0,9,8,13,7,12,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step304540 : Forces 13 101 13 [1,4,6,0,3,0,9,8,0,7,12,2] [] Required := by
  refine splitGap ?_ step377645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377646⟩, True.intro⟩, step377647⟩, True.intro⟩, True.intro⟩, step377648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211917 : Forces 13 101 12 [1,4,6,0,3,0,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step304536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304537⟩, True.intro⟩, step304538⟩, True.intro⟩, True.intro⟩, step304539⟩, True.intro⟩, step304540⟩, True.intro⟩
  decide +kernel

theorem step135302 : Forces 13 101 11 [1,4,6,0,3,0,9,8,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step211917
  decide +kernel

theorem step75412 : Forces 13 101 10 [1,4,6,0,3,0,9,8,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step135302
  decide +kernel

theorem step75413 : Forces 13 101 10 [1,4,6,0,3,0,0,8,9,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75414 : Forces 13 101 10 [1,4,6,0,3,0,0,8,0,7,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35458 : Forces 13 101 9 [1,4,6,0,3,0,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step75409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75410⟩, True.intro⟩, step75411⟩, step75412⟩, True.intro⟩, step75413⟩, True.intro⟩, step75414⟩, True.intro⟩
  decide +kernel

theorem step35459 : Forces 13 101 9 [1,4,6,0,3,0,0,0,8,7,0,2] [] Required := by
  refine priced 9999 [(909,p 0x64c5a862d255544831468a41852082902),(227,p 0x64c5a862d25533c731458a41852082902),(1364,p 0x316b2279a318a),(227,p 0x316b2239ce)] ?_
  decide +kernel

theorem step35460 : Forces 13 101 9 [1,4,6,0,3,0,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15838 : Forces 13 101 8 [1,4,6,0,3,0,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step35454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35455⟩, True.intro⟩, step35456⟩, step35457⟩, step35458⟩, step35459⟩, True.intro⟩, step35460⟩, True.intro⟩
  decide +kernel

theorem step15839 : Forces 13 101 8 [1,4,6,0,3,0,0,0,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x154d13c63182108)] ?_
  decide +kernel

theorem step7286 : Forces 13 101 7 [1,4,6,0,3,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step15832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15833⟩, True.intro⟩, step15834⟩, step15835⟩, step15836⟩, step15837⟩, step15838⟩, step15839⟩, True.intro⟩
  decide +kernel

theorem step7287 : Forces 13 101 7 [1,4,0,6,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(179,p 0x196596554c8314418834518828c2),(178,p 0x19659653448314398834518828c2),(357,p 0x196595d344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step15840 : Forces 13 101 8 [1,4,0,0,3,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step15841 : Forces 13 101 8 [1,4,7,0,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2caa992730839468c41862083102),(454,p 0xcb2ba6890730739468c41852082902),(455,p 0xcaa9a239ce),(3636,p 0xbaa9a239ce),(455,p 0x2eaa64210)] ?_
  decide +kernel

theorem step15842 : Forces 13 101 8 [1,4,0,7,3,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step35461 : Forces 13 101 9 [1,4,0,0,3,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step35462 : Forces 13 101 9 [1,4,8,0,3,6,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step35463 : Forces 13 101 9 [1,4,0,8,3,6,7,0,0,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32cb2c9483894184a0a34518828c2),(588,p 0x32cb2b928388418420a2c518828c2),(589,p 0xcb2aa6420e1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step35464 : Forces 13 101 9 [1,4,0,0,3,6,7,8,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step35465 : Forces 13 101 9 [1,4,0,0,3,6,7,0,8,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x657294910840b1c318818c2),(1904,p 0x5ad6)] ?_
  decide +kernel

theorem step35466 : Forces 13 101 9 [1,4,0,0,3,6,7,0,0,8,0,2] [] Required := by
  refine priced 10002 [(351,p 0x64c5a8cb2620e29061482913c718838c2),(789,p 0x3262d4553210710830d1c318818c2),(790,p 0x64c5a8a90840b1c318818c2),(88,p 0x62d64c84202108)] ?_
  decide +kernel

theorem step35467 : Forces 13 101 9 [1,4,0,0,3,6,7,0,0,0,8,2] [] Required := by
  refine priced 10000 [(294,p 0x32cb2520e25061282913c618830c2),(588,p 0x19553210710830d1c318818c2),(883,p 0xcaa990838d1c318818c2),(588,p 0xba6890838b1c318818c2),(1471,p 0x4a52)] ?_
  decide +kernel

theorem step15843 : Forces 13 101 8 [1,4,0,0,3,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35462⟩, step35463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35464⟩, step35465⟩, step35466⟩, step35467⟩, True.intro⟩
  decide +kernel

end Pure13L101
