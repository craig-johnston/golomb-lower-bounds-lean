import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6810 : Forces 15 137 11 [1,6,8,0,4,0,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step6811 : Forces 15 137 11 [1,6,8,10,4,0,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step6812 : Forces 15 137 11 [1,6,8,0,4,10,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step15555 : Forces 15 137 12 [1,6,8,0,4,0,10,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15556 : Forces 15 137 12 [1,6,8,11,4,0,10,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step15557 : Forces 15 137 12 [1,6,8,0,4,11,10,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step27376 : Forces 15 137 13 [1,6,8,0,4,0,10,11,9,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27377 : Forces 15 137 13 [1,6,8,12,4,0,10,11,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step27378 : Forces 15 137 13 [1,6,8,0,4,12,10,11,9,0,0,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1d75d314916a40a51c78c41852082902),(417,p 0x75954a5242908)] ?_
  decide +kernel

theorem step27379 : Forces 15 137 13 [1,6,8,0,4,0,10,11,9,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34702 : Forces 15 137 14 [1,6,8,0,4,0,10,11,9,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34703 : Forces 15 137 14 [1,6,8,13,4,0,10,11,9,0,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step34704 : Forces 15 137 14 [1,6,8,0,4,13,10,11,9,0,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc59d314916a40a51c78c41852082902),(1,p 0x74e62cc96a48a52068a41852082902),(3,p 0xc6305294)] ?_
  decide +kernel

theorem step34705 : Forces 15 137 14 [1,6,8,0,4,0,10,11,9,13,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step34706 : Forces 15 137 14 [1,6,8,0,4,0,10,11,9,0,12,13,3,2] [] Required := by
  refine collision 6 9 10 14 30 ?_
  decide +kernel

theorem step27380 : Forces 15 137 13 [1,6,8,0,4,0,10,11,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step34702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34703⟩, True.intro⟩, step34704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34705⟩, True.intro⟩, step34706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27381 : Forces 15 137 13 [1,6,8,0,4,0,10,11,9,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15558 : Forces 15 137 12 [1,6,8,0,4,0,10,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27377⟩, True.intro⟩, step27378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27379⟩, step27380⟩, step27381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27382 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27383 : Forces 15 137 13 [1,6,8,12,4,0,10,0,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step27384 : Forces 15 137 13 [1,6,8,0,4,12,10,0,9,11,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step34707 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34708 : Forces 15 137 14 [1,6,8,13,4,0,10,12,9,11,0,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step34709 : Forces 15 137 14 [1,6,8,0,4,13,10,12,9,11,0,0,3,2] [] Required := by
  refine priced 9999 [(75,p 0x75d396a1cb48b5a088e41862083102),(18,p 0x75d396a18b48b5a088c41862083102),(75,p 0x75d396a18b48b5a078c41862083102),(654,p 0x75d396a18b48b5a078c41852082902),(38,p 0xeba5ad42d691a2106),(37,p 0x74c5ac2108),(262,p 0x74b5ac2108),(37,p 0x3a5ad6),(150,p 0x365ad6),(56,p 0x325ad6)] ?_
  decide +kernel

theorem step34710 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,11,13,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step34711 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step27385 : Forces 15 137 13 [1,6,8,0,4,0,10,12,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step34707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34708⟩, True.intro⟩, step34709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34710⟩, step34711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27386 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27387 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15559 : Forces 15 137 12 [1,6,8,0,4,0,10,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27383⟩, True.intro⟩, step27384⟩, True.intro⟩, step27385⟩, True.intro⟩, True.intro⟩, step27386⟩, step27387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27388 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27389 : Forces 15 137 13 [1,6,8,12,4,0,10,0,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27390 : Forces 15 137 13 [1,6,8,0,4,12,10,0,9,0,11,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62ce9aa497290712830941478e41862083102),(435,p 0x74e62cc96a495250710830841468a41852082902),(2173,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step34712 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34713 : Forces 15 137 14 [1,6,8,13,4,0,10,12,9,0,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step34714 : Forces 15 137 14 [1,6,8,0,4,13,10,12,9,0,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc59d314916a40a51c78c41852082902),(1,p 0x74e62cc96a48a52068a41852082902),(3,p 0xc6305294)] ?_
  decide +kernel

theorem step34715 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,13,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step34716 : Forces 15 137 14 [1,6,8,0,4,0,10,12,9,0,11,13,3,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step27391 : Forces 15 137 13 [1,6,8,0,4,0,10,12,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step34712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34713⟩, True.intro⟩, step34714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34715⟩, True.intro⟩, step34716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27392 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,12,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27393 : Forces 15 137 13 [1,6,8,0,4,0,10,0,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15560 : Forces 15 137 12 [1,6,8,0,4,0,10,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27389⟩, True.intro⟩, step27390⟩, True.intro⟩, step27391⟩, True.intro⟩, step27392⟩, True.intro⟩, step27393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15561 : Forces 15 137 12 [1,6,8,0,4,0,10,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6813 : Forces 15 137 11 [1,6,8,0,4,0,10,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15556⟩, True.intro⟩, step15557⟩, True.intro⟩, step15558⟩, True.intro⟩, step15559⟩, step15560⟩, step15561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15562 : Forces 15 137 12 [1,6,8,0,4,0,0,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step15563 : Forces 15 137 12 [1,6,8,11,4,0,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step15564 : Forces 15 137 12 [1,6,8,0,4,11,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15565 : Forces 15 137 12 [1,6,8,0,4,0,11,10,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(659,p 0xebae96a48b520528e4c931468c41852082902),(220,p 0xebae96a48b520528e4c831468a41852082902),(110,p 0xebac96a48a520528e44831468a41852082902),(440,p 0xeae52943463142108)] ?_
  decide +kernel

theorem step15566 : Forces 15 137 12 [1,6,8,0,4,0,0,10,9,11,0,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d4316916b4154c931468c41852082902),(465,p 0xeba72d42d6916b4154c931468c41852082902),(232,p 0xeba72d42d6916b4154c831468c41852082902),(117,p 0x3a5ad644d18c5162106),(348,p 0xe96b5913463142108)] ?_
  decide +kernel

theorem step15567 : Forces 15 137 12 [1,6,8,0,4,0,0,10,9,0,11,0,3,2] [] Required := by
  refine priced 10003 [(492,p 0xe9cc59d314916a4154c931468c41852082902),(328,p 0xe9cc59d2d4916a4154c931468c41852082902),(164,p 0xe9cc5992d4914a41344831468a41852082902),(327,p 0x398c14a5113463142108)] ?_
  decide +kernel

theorem step15568 : Forces 15 137 12 [1,6,8,0,4,0,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6814 : Forces 15 137 11 [1,6,8,0,4,0,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15563⟩, True.intro⟩, step15564⟩, step15565⟩, True.intro⟩, True.intro⟩, step15566⟩, step15567⟩, step15568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15569 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x1d74b5a85ad255344731468841842082102),(2,p 0x3a5ad64d13c63142108)] ?_
  decide +kernel

theorem step15570 : Forces 15 137 12 [1,6,8,11,4,0,0,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step15571 : Forces 15 137 12 [1,6,8,0,4,11,0,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step27394 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27395 : Forces 15 137 13 [1,6,8,12,4,0,11,0,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27396 : Forces 15 137 13 [1,6,8,0,4,12,11,0,9,10,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step34717 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34718 : Forces 15 137 14 [1,6,8,13,4,0,11,12,9,10,0,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step34719 : Forces 15 137 14 [1,6,8,0,4,13,11,12,9,10,0,0,3,2] [] Required := by
  refine priced 9999 [(75,p 0x75d396a1cb48b5a088e41862083102),(18,p 0x75d396a18b48b5a088c41862083102),(75,p 0x75d396a18b48b5a078c41862083102),(654,p 0x75d396a18b48b5a078c41852082902),(38,p 0xeba5ad42d691a2106),(37,p 0x74c5ac2108),(262,p 0x74b5ac2108),(37,p 0x3a5ad6),(150,p 0x365ad6),(56,p 0x325ad6)] ?_
  decide +kernel

theorem step34720 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,10,13,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step34721 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step27397 : Forces 15 137 13 [1,6,8,0,4,0,11,12,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step34717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34718⟩, True.intro⟩, step34719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34720⟩, step34721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27398 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,10,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27399 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,10,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15572 : Forces 15 137 12 [1,6,8,0,4,0,11,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27395⟩, True.intro⟩, step27396⟩, True.intro⟩, step27397⟩, True.intro⟩, True.intro⟩, step27398⟩, step27399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15573 : Forces 15 137 12 [1,6,8,0,4,0,0,11,9,10,0,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d4316916b4154c931468c41852082902),(465,p 0xeba72d42d6916b4154c931468c41852082902),(232,p 0xeba72d42d6916b4154c831468c41852082902),(117,p 0x3a5ad644d18c5162106),(348,p 0xe96b5913463142108)] ?_
  decide +kernel

theorem step15574 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,10,11,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15575 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6815 : Forces 15 137 11 [1,6,8,0,4,0,0,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step15569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15570⟩, True.intro⟩, step15571⟩, step15572⟩, step15573⟩, True.intro⟩, True.intro⟩, step15574⟩, step15575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15576 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step15577 : Forces 15 137 12 [1,6,8,11,4,0,0,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step15578 : Forces 15 137 12 [1,6,8,0,4,11,0,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step27400 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27401 : Forces 15 137 13 [1,6,8,12,4,0,11,0,9,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27402 : Forces 15 137 13 [1,6,8,0,4,12,11,0,9,0,10,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62ce9aa497290712830941478e41862083102),(435,p 0x74e62cc96a495250710830841468a41852082902),(2173,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step34722 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34723 : Forces 15 137 14 [1,6,8,13,4,0,11,12,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step41974 : Forces 15 137 17 [1,6,8,0,4,13,11,12,9,0,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41975 : Forces 15 137 17 [1,6,8,16,4,13,11,12,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step41976 : Forces 15 137 17 [1,6,8,0,4,13,11,12,9,16,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step41977 : Forces 15 137 17 [1,6,8,0,4,13,11,12,9,0,10,16,3,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step40231 : Forces 15 137 16 [1,6,8,0,4,13,11,12,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step41974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41976⟩, True.intro⟩, step41977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38283 : Forces 15 137 15 [1,6,8,0,4,13,11,12,9,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step40231
  decide +kernel

theorem step34724 : Forces 15 137 14 [1,6,8,0,4,13,11,12,9,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step38283
  decide +kernel

theorem step34725 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,13,10,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step34726 : Forces 15 137 14 [1,6,8,0,4,0,11,12,9,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step27403 : Forces 15 137 13 [1,6,8,0,4,0,11,12,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step34722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34723⟩, True.intro⟩, step34724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34725⟩, True.intro⟩, step34726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27404 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,12,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27405 : Forces 15 137 13 [1,6,8,0,4,0,11,0,9,0,10,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15579 : Forces 15 137 12 [1,6,8,0,4,0,11,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27401⟩, True.intro⟩, step27402⟩, True.intro⟩, step27403⟩, True.intro⟩, step27404⟩, True.intro⟩, step27405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27406 : Forces 15 137 13 [1,6,8,0,4,0,0,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step27407 : Forces 15 137 13 [1,6,8,12,4,0,0,11,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step27408 : Forces 15 137 13 [1,6,8,0,4,12,0,11,9,0,10,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62ce9aa48b520a92730939478c41862083102),(513,p 0x1cc60a52839ce)] ?_
  decide +kernel

theorem step34727 : Forces 15 137 14 [1,6,8,0,4,0,12,11,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34728 : Forces 15 137 14 [1,6,8,13,4,0,12,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step41978 : Forces 15 137 17 [1,6,8,0,4,13,12,11,9,0,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41979 : Forces 15 137 17 [1,6,8,16,4,13,12,11,9,0,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step41980 : Forces 15 137 17 [1,6,8,0,4,13,12,11,9,16,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step41981 : Forces 15 137 17 [1,6,8,0,4,13,12,11,9,0,10,16,3,2] [] Required := by
  refine collision 4 7 10 13 29 ?_
  decide +kernel

theorem step40232 : Forces 15 137 16 [1,6,8,0,4,13,12,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step41978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41980⟩, True.intro⟩, step41981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38284 : Forces 15 137 15 [1,6,8,0,4,13,12,11,9,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step40232
  decide +kernel

theorem step34729 : Forces 15 137 14 [1,6,8,0,4,13,12,11,9,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step38284
  decide +kernel

theorem step34730 : Forces 15 137 14 [1,6,8,0,4,0,12,11,9,13,10,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step34731 : Forces 15 137 14 [1,6,8,0,4,0,12,11,9,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step27409 : Forces 15 137 13 [1,6,8,0,4,0,12,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step34727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34728⟩, True.intro⟩, step34729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34730⟩, True.intro⟩, step34731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27410 : Forces 15 137 13 [1,6,8,0,4,0,0,11,9,12,10,0,3,2] [] Required := by
  refine priced 9999 [(227,p 0x3a7316398a1cc49754931478c41862083102),(228,p 0x3a7316398a1ac4954c931478c41852082902),(227,p 0x3a7316398a1ac4954c931468c41852082902),(227,p 0x3a7316398a18c4954c831468c41852082902)] ?_
  decide +kernel

theorem step27411 : Forces 15 137 13 [1,6,8,0,4,0,0,11,9,0,10,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15580 : Forces 15 137 12 [1,6,8,0,4,0,0,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27407⟩, True.intro⟩, step27408⟩, step27409⟩, True.intro⟩, True.intro⟩, step27410⟩, True.intro⟩, step27411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15581 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,11,10,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15582 : Forces 15 137 12 [1,6,8,0,4,0,0,0,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6816 : Forces 15 137 11 [1,6,8,0,4,0,0,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step15576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15577⟩, True.intro⟩, step15578⟩, step15579⟩, step15580⟩, True.intro⟩, step15581⟩, True.intro⟩, step15582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6817 : Forces 15 137 11 [1,6,8,0,4,0,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2820 : Forces 15 137 10 [1,6,8,0,4,0,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6811⟩, True.intro⟩, step6812⟩, step6813⟩, step6814⟩, True.intro⟩, step6815⟩, step6816⟩, step6817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6818 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54c831478c41852082902),(2,p 0x3ae96b51755344731468841842082102),(2,p 0xe96b5954d13c63142108)] ?_
  decide +kernel

theorem step6819 : Forces 15 137 11 [1,6,8,10,4,0,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step6820 : Forces 15 137 11 [1,6,8,0,4,10,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step15583 : Forces 15 137 12 [1,6,8,0,4,0,10,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step15584 : Forces 15 137 12 [1,6,8,11,4,0,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step15585 : Forces 15 137 12 [1,6,8,0,4,11,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step15586 : Forces 15 137 12 [1,6,8,0,4,0,10,11,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba72d45cb4a0524e4c831468c41852082902),(834,p 0x7572d6a2a4a503c63142908)] ?_
  decide +kernel

theorem step27412 : Forces 15 137 13 [1,6,8,0,4,0,10,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27413 : Forces 15 137 13 [1,6,8,12,4,0,10,0,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step27414 : Forces 15 137 13 [1,6,8,0,4,12,10,0,11,9,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step34732 : Forces 15 137 14 [1,6,8,0,4,0,10,12,11,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34733 : Forces 15 137 14 [1,6,8,13,4,0,10,12,11,9,0,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step34734 : Forces 15 137 14 [1,6,8,0,4,13,10,12,11,9,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step34735 : Forces 15 137 14 [1,6,8,0,4,0,10,12,11,9,13,0,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step34736 : Forces 15 137 14 [1,6,8,0,4,0,10,12,11,9,0,13,3,2] [] Required := by
  refine priced 9999 [(769,p 0x74e5a85ad244831468a41852082902),(1539,p 0x5ad63463142908),(1538,p 0xb5ac318c)] ?_
  decide +kernel

theorem step27415 : Forces 15 137 13 [1,6,8,0,4,0,10,12,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step34732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34733⟩, True.intro⟩, step34734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34735⟩, step34736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27416 : Forces 15 137 13 [1,6,8,0,4,0,10,0,11,9,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27417 : Forces 15 137 13 [1,6,8,0,4,0,10,0,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15587 : Forces 15 137 12 [1,6,8,0,4,0,10,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27413⟩, True.intro⟩, step27414⟩, True.intro⟩, step27415⟩, True.intro⟩, True.intro⟩, step27416⟩, step27417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15588 : Forces 15 137 12 [1,6,8,0,4,0,10,0,0,9,11,0,3,2] [] Required := by
  refine priced 68 [(2,p 0xe9cc58e628dae520e4c931478c41852082902),(4,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x74d62caa6420e3c73142908),(1,p 0x18c61321081a318a)] ?_
  decide +kernel

theorem step15589 : Forces 15 137 12 [1,6,8,0,4,0,10,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6821 : Forces 15 137 11 [1,6,8,0,4,0,10,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15584⟩, True.intro⟩, step15585⟩, True.intro⟩, step15586⟩, step15587⟩, True.intro⟩, step15588⟩, step15589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6822 : Forces 15 137 11 [1,6,8,0,4,0,0,10,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b9694154c831468c41852082902),(477,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step15590 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x1d74b5a85ad255344731468841842082102),(2,p 0x3a5ad64d13c63142108)] ?_
  decide +kernel

theorem step15591 : Forces 15 137 12 [1,6,8,11,4,0,0,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step15592 : Forces 15 137 12 [1,6,8,0,4,11,0,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step27418 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27419 : Forces 15 137 13 [1,6,8,12,4,0,11,0,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27420 : Forces 15 137 13 [1,6,8,0,4,12,11,0,10,9,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step34737 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34738 : Forces 15 137 14 [1,6,8,13,4,0,11,12,10,9,0,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step34739 : Forces 15 137 14 [1,6,8,0,4,13,11,12,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(75,p 0x75d396a1cb48b5a088e41862083102),(18,p 0x75d396a18b48b5a088c41862083102),(75,p 0x75d396a18b48b5a078c41862083102),(654,p 0x75d396a18b48b5a078c41852082902),(38,p 0xeba5ad42d691a2106),(37,p 0x74c5ac2108),(262,p 0x74b5ac2108),(37,p 0x3a5ad6),(150,p 0x365ad6),(56,p 0x325ad6)] ?_
  decide +kernel

theorem step34740 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,9,13,0,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step34741 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,9,0,13,3,2] [] Required := by
  refine priced 9999 [(769,p 0x74e5a85ad244831468a41852082902),(1539,p 0x5ad63463142908),(1538,p 0xb5ac318c)] ?_
  decide +kernel

theorem step27421 : Forces 15 137 13 [1,6,8,0,4,0,11,12,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step34737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34738⟩, True.intro⟩, step34739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34740⟩, step34741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27422 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,9,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27423 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15593 : Forces 15 137 12 [1,6,8,0,4,0,11,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27419⟩, True.intro⟩, step27420⟩, True.intro⟩, step27421⟩, True.intro⟩, True.intro⟩, step27422⟩, step27423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15594 : Forces 15 137 12 [1,6,8,0,4,0,0,11,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d4316916b4154c931468c41852082902),(465,p 0xeba72d42d6916b4154c931468c41852082902),(232,p 0xeba72d42d6916b4154c831468c41852082902),(117,p 0x3a5ad644d18c5162106),(348,p 0xe96b5913463142108)] ?_
  decide +kernel

theorem step15595 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,9,11,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15596 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6823 : Forces 15 137 11 [1,6,8,0,4,0,0,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15591⟩, True.intro⟩, step15592⟩, step15593⟩, step15594⟩, True.intro⟩, True.intro⟩, step15595⟩, step15596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6824 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,9,10,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d54c831478c41852082902),(434,p 0x1cc6154d13c63142108)] ?_
  decide +kernel

theorem step6825 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2821 : Forces 15 137 10 [1,6,8,0,4,0,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step6818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6819⟩, True.intro⟩, step6820⟩, step6821⟩, step6822⟩, step6823⟩, True.intro⟩, step6824⟩, step6825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6826 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d54c831478c41852082902),(2,p 0x3a73165d755344731468841842082102),(2,p 0x73185554d13c63142108)] ?_
  decide +kernel

theorem step6827 : Forces 15 137 11 [1,6,8,10,4,0,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step6828 : Forces 15 137 11 [1,6,8,0,4,10,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step6829 : Forces 15 137 11 [1,6,8,0,4,0,10,0,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3acae520e4c931478c41852082902),(80,p 0x1d398b3abae520e4c831468a41852082902),(79,p 0x1d398b3abaa4a0e44831468a41852082902),(79,p 0x74e62cbaa992838f1cc5162106),(159,p 0x74e62cbaa990838f1cc5162106)] ?_
  decide +kernel

theorem step6830 : Forces 15 137 11 [1,6,8,0,4,0,0,10,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(638,p 0x1d398b3ab9694154c931468c41852082902),(284,p 0x1d398b3ab9694134c831468a41852082902),(71,p 0x1d398b36b94941344831468a41852082902),(142,p 0x74e62cbaa4a504cf1cc5162106),(142,p 0x6b185494a479a318a)] ?_
  decide +kernel

theorem step15597 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step15598 : Forces 15 137 12 [1,6,8,11,4,0,0,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step15599 : Forces 15 137 12 [1,6,8,0,4,11,0,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step27424 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27425 : Forces 15 137 13 [1,6,8,12,4,0,11,0,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27426 : Forces 15 137 13 [1,6,8,0,4,12,11,0,10,0,9,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62ce9aa497290712830941478e41862083102),(435,p 0x74e62cc96a495250710830841468a41852082902),(2173,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step34742 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34743 : Forces 15 137 14 [1,6,8,13,4,0,11,12,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step34744 : Forces 15 137 14 [1,6,8,0,4,13,11,12,10,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc59d314916a40a51c78c41852082902),(1,p 0x74e62cc96a48a52068a41852082902),(3,p 0xc6305294)] ?_
  decide +kernel

theorem step34745 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,13,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step34746 : Forces 15 137 14 [1,6,8,0,4,0,11,12,10,0,9,13,3,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step27427 : Forces 15 137 13 [1,6,8,0,4,0,11,12,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step34742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34743⟩, True.intro⟩, step34744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34745⟩, True.intro⟩, step34746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27428 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,12,9,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27429 : Forces 15 137 13 [1,6,8,0,4,0,11,0,10,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15600 : Forces 15 137 12 [1,6,8,0,4,0,11,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27425⟩, True.intro⟩, step27426⟩, True.intro⟩, step27427⟩, True.intro⟩, step27428⟩, True.intro⟩, step27429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27430 : Forces 15 137 13 [1,6,8,0,4,0,0,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step27431 : Forces 15 137 13 [1,6,8,12,4,0,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a99062873103186),(2,p 0xe9cc5972d4914a4134473143188),(2,p 0x731854a52489e318a)] ?_
  decide +kernel

theorem step27432 : Forces 15 137 13 [1,6,8,0,4,12,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x74e62ce9aa48b520a92730939478c41862083102),(513,p 0x1cc60a52839ce)] ?_
  decide +kernel

theorem step34747 : Forces 15 137 14 [1,6,8,0,4,0,12,11,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34748 : Forces 15 137 14 [1,6,8,13,4,0,12,11,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step34749 : Forces 15 137 14 [1,6,8,0,4,13,12,11,10,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc59d314916a40a51c78c41852082902),(1,p 0x74e62cc96a48a52068a41852082902),(3,p 0xc6305294)] ?_
  decide +kernel

theorem step34750 : Forces 15 137 14 [1,6,8,0,4,0,12,11,10,13,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step34751 : Forces 15 137 14 [1,6,8,0,4,0,12,11,10,0,9,13,3,2] [] Required := by
  refine priced 9999 [(256,p 0x64b524529044831468a41852082902),(1026,p 0x64b524529044731458a41842082102),(769,p 0x2e52923c73142908)] ?_
  decide +kernel

theorem step27433 : Forces 15 137 13 [1,6,8,0,4,0,12,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step34747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34748⟩, True.intro⟩, step34749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34750⟩, True.intro⟩, step34751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27434 : Forces 15 137 13 [1,6,8,0,4,0,0,11,10,12,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step27435 : Forces 15 137 13 [1,6,8,0,4,0,0,11,10,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step15601 : Forces 15 137 12 [1,6,8,0,4,0,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27431⟩, True.intro⟩, step27432⟩, step27433⟩, True.intro⟩, True.intro⟩, step27434⟩, True.intro⟩, step27435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15602 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,11,9,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15603 : Forces 15 137 12 [1,6,8,0,4,0,0,0,10,0,9,11,3,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step6831 : Forces 15 137 11 [1,6,8,0,4,0,0,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step15597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15598⟩, True.intro⟩, step15599⟩, step15600⟩, step15601⟩, True.intro⟩, step15602⟩, True.intro⟩, step15603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6832 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,10,9,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d54c831478c41852082902),(434,p 0x1cc6154d13c63142108)] ?_
  decide +kernel

theorem step6833 : Forces 15 137 11 [1,6,8,0,4,0,0,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2822 : Forces 15 137 10 [1,6,8,0,4,0,0,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step6826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6827⟩, True.intro⟩, step6828⟩, step6829⟩, step6830⟩, step6831⟩, step6832⟩, True.intro⟩, step6833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2823 : Forces 15 137 10 [1,6,8,0,4,0,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1605 : Forces 15 137 9 [1,6,0,8,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(49,p 0x75d7595d54c9314418834618830c2),(728,p 0x75d7595d54c8314398834518828c2),(48,p 0x75d6575554c8314398834518828c2),(97,p 0x75d6575554c831439882c518828c2),(49,p 0x75d6575534c831439882c518828c2),(48,p 0x7595555533c631431882c418820c2),(49,p 0x398c2689e318c)] ?_
  decide +kernel

theorem step1606 : Forces 15 137 9 [1,6,0,0,4,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(694,p 0x75d75b5d524e612728f34618830c2),(139,p 0x75d5d54d120e60e728b1c318818c2),(139,p 0x7595d54d120e60e728b1c318818c2),(139,p 0x7595d54d11ce60e728b1c318818c2),(139,p 0x3abaaaa688e73091c318818c2)] ?_
  decide +kernel

end Pure15L137
