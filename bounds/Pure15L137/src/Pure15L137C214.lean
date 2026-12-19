import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6266 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14572 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step14573 : Forces 15 137 12 [1,3,10,11,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step14574 : Forces 15 137 12 [1,3,10,0,9,11,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step25884 : Forces 15 137 13 [1,3,10,0,9,0,8,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25885 : Forces 15 137 13 [1,3,10,12,9,0,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step25886 : Forces 15 137 13 [1,3,10,0,9,12,8,11,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step40016 : Forces 15 137 16 [1,3,10,0,9,0,8,11,12,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step40017 : Forces 15 137 16 [1,3,10,15,9,0,8,11,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step40018 : Forces 15 137 16 [1,3,10,0,9,15,8,11,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step40019 : Forces 15 137 16 [1,3,10,0,9,0,8,11,12,6,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step41633 : Forces 15 137 17 [1,3,10,0,9,0,8,11,12,6,0,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c831478c41852082902),(2,p 0x74b5a85ad244731468841842082102),(2,p 0x5ad63c63142108)] ?_
  decide +kernel

theorem step41634 : Forces 15 137 17 [1,3,10,16,9,0,8,11,12,6,0,15,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step42393 : Forces 15 137 18 [1,3,10,0,9,16,8,11,12,6,0,15,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a078c41852082902),(2,p 0xe96b50b5a468841842082102),(2,p 0xb5ac2108)] ?_
  decide +kernel

theorem step42394 : Forces 15 137 18 [1,3,10,17,9,16,8,11,12,6,0,15,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step42395 : Forces 15 137 18 [1,3,10,0,9,16,8,11,12,6,17,15,5,2] [] Required := by
  refine collision 6 10 10 13 37 ?_
  decide +kernel

theorem step41635 : Forces 15 137 17 [1,3,10,0,9,16,8,11,12,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step42393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41636 : Forces 15 137 17 [1,3,10,0,9,0,8,11,12,6,16,15,5,2] [] Required := by
  refine collision 9 11 11 14 22 ?_
  decide +kernel

theorem step40020 : Forces 15 137 16 [1,3,10,0,9,0,8,11,12,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step41633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41634⟩, True.intro⟩, step41635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37648 : Forces 15 137 15 [1,3,10,0,9,0,8,11,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step40016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40017⟩, True.intro⟩, step40018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40019⟩, step40020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33537 : Forces 15 137 14 [1,3,10,0,9,0,8,11,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37648
  decide +kernel

theorem step25887 : Forces 15 137 13 [1,3,10,0,9,0,8,11,12,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step33537
  decide +kernel

theorem step25888 : Forces 15 137 13 [1,3,10,0,9,0,8,11,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step25889 : Forces 15 137 13 [1,3,10,0,9,0,8,11,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14575 : Forces 15 137 12 [1,3,10,0,9,0,8,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25885⟩, True.intro⟩, step25886⟩, True.intro⟩, True.intro⟩, step25887⟩, True.intro⟩, step25888⟩, step25889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25890 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step25891 : Forces 15 137 13 [1,3,10,12,9,0,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step25892 : Forces 15 137 13 [1,3,10,0,9,12,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step40021 : Forces 15 137 16 [1,3,10,0,9,0,8,12,11,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step40022 : Forces 15 137 16 [1,3,10,15,9,0,8,12,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step40023 : Forces 15 137 16 [1,3,10,0,9,15,8,12,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step40024 : Forces 15 137 16 [1,3,10,0,9,0,8,12,11,6,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73144c831468a41852082902)] ?_
  decide +kernel

theorem step40025 : Forces 15 137 16 [1,3,10,0,9,0,8,12,11,6,0,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step37649 : Forces 15 137 15 [1,3,10,0,9,0,8,12,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step40021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40022⟩, True.intro⟩, step40023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40024⟩, step40025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33538 : Forces 15 137 14 [1,3,10,0,9,0,8,12,11,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37649
  decide +kernel

theorem step25893 : Forces 15 137 13 [1,3,10,0,9,0,8,12,11,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step33538
  decide +kernel

theorem step25894 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,6,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step25895 : Forces 15 137 13 [1,3,10,0,9,0,8,0,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14576 : Forces 15 137 12 [1,3,10,0,9,0,8,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25891⟩, True.intro⟩, step25892⟩, True.intro⟩, step25893⟩, True.intro⟩, True.intro⟩, step25894⟩, step25895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14577 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0xe9cc58e628cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step14578 : Forces 15 137 12 [1,3,10,0,9,0,8,0,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa520e44731468a41852082902),(477,p 0xb5acaa6420e3c63142108),(952,p 0x2d6b2a42103c63142108)] ?_
  decide +kernel

theorem step6267 : Forces 15 137 11 [1,3,10,0,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14573⟩, True.intro⟩, step14574⟩, True.intro⟩, step14575⟩, step14576⟩, True.intro⟩, step14577⟩, step14578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6268 : Forces 15 137 11 [1,3,0,10,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step14579 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250610828f34518828c2),(2,p 0xeba5ad45d5250710830d24418820c2),(2,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step14580 : Forces 15 137 12 [1,3,11,0,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(282,p 0xeba72d47572d0714830a41488e41872083902),(281,p 0xeba72d4657290712830841478c41852082902),(141,p 0xeba72d45d5290710830841468a41852082902),(845,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step14581 : Forces 15 137 12 [1,3,0,11,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0xeba72d4757290714830941442083c718838c2),(445,p 0x75d396a32b948389418420a34518828c2),(222,p 0x75d396a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step14582 : Forces 15 137 12 [1,3,0,0,9,10,8,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14583 : Forces 15 137 12 [1,3,0,0,9,10,8,0,11,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14584 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e250610828f34518828c2),(434,p 0x398c2a99083891c318818c2)] ?_
  decide +kernel

theorem step14585 : Forces 15 137 12 [1,3,0,0,9,10,8,0,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6269 : Forces 15 137 11 [1,3,0,0,9,10,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14580⟩, step14581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14582⟩, step14583⟩, True.intro⟩, step14584⟩, step14585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14586 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25896 : Forces 15 137 13 [1,3,11,0,9,0,8,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25897 : Forces 15 137 13 [1,3,11,12,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step25898 : Forces 15 137 13 [1,3,11,0,9,12,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25899 : Forces 15 137 13 [1,3,11,0,9,0,8,10,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step25900 : Forces 15 137 13 [1,3,11,0,9,0,8,10,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step25901 : Forces 15 137 13 [1,3,11,0,9,0,8,10,0,6,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45ca4a0524e44831468a41852082902),(1,p 0x2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step14587 : Forces 15 137 12 [1,3,11,0,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25897⟩, True.intro⟩, step25898⟩, True.intro⟩, True.intro⟩, step25899⟩, True.intro⟩, step25900⟩, step25901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14588 : Forces 15 137 12 [1,3,0,11,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14589 : Forces 15 137 12 [1,3,0,0,9,11,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0524e292612928f34518828c2),(232,p 0x75d396a2e5a50292712930f2c518828c2),(465,p 0x75d396a2e5250292712930f2c518828c2),(465,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step14590 : Forces 15 137 12 [1,3,0,0,9,0,8,10,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a16b48b5a0990628f2c518828c2),(834,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14591 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96940a49c990628f34518828c2),(434,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14592 : Forces 15 137 12 [1,3,0,0,9,0,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6270 : Forces 15 137 11 [1,3,0,0,9,0,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14587⟩, step14588⟩, True.intro⟩, step14589⟩, True.intro⟩, True.intro⟩, step14590⟩, True.intro⟩, step14591⟩, step14592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14593 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25902 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step25903 : Forces 15 137 13 [1,3,11,12,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step25904 : Forces 15 137 13 [1,3,11,0,9,12,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step33539 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step33540 : Forces 15 137 14 [1,3,11,13,9,0,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step33541 : Forces 15 137 14 [1,3,11,0,9,13,8,12,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step33542 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,6,13,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step33543 : Forces 15 137 14 [1,3,11,0,9,0,8,12,10,6,0,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step25905 : Forces 15 137 13 [1,3,11,0,9,0,8,12,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step33539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33540⟩, True.intro⟩, step33541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33542⟩, step33543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25906 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,6,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step25907 : Forces 15 137 13 [1,3,11,0,9,0,8,0,10,6,0,12,5,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e44831468a41852082902),(455,p 0x2d6b26420e3c63142108),(454,p 0xb5ac42103c63142108),(909,p 0x1084063182108)] ?_
  decide +kernel

theorem step14594 : Forces 15 137 12 [1,3,11,0,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25903⟩, True.intro⟩, step25904⟩, True.intro⟩, step25905⟩, True.intro⟩, True.intro⟩, step25906⟩, step25907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14595 : Forces 15 137 12 [1,3,0,11,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xeba72d439692e5a0e549314418834618830c2),(151,p 0xeba72d431692e520e4c831439882c518828c2),(303,p 0xeba72d431692a520e4c831439882c518828c2),(455,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step14596 : Forces 15 137 12 [1,3,0,0,9,11,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14597 : Forces 15 137 12 [1,3,0,0,9,0,8,11,10,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0a90628f2c518828c2),(1,p 0x1d5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step14598 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step14599 : Forces 15 137 12 [1,3,0,0,9,0,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6271 : Forces 15 137 11 [1,3,0,0,9,0,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14594⟩, step14595⟩, True.intro⟩, step14596⟩, True.intro⟩, step14597⟩, True.intro⟩, True.intro⟩, step14598⟩, step14599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6272 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14600 : Forces 15 137 12 [1,3,0,0,9,0,8,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14601 : Forces 15 137 12 [1,3,11,0,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14602 : Forces 15 137 12 [1,3,0,11,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8cae520e4c8314398834518828c2),(1,p 0x74e5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step14603 : Forces 15 137 12 [1,3,0,0,9,11,8,0,0,6,0,10,5,2] [] Required := by
  refine priced 100 [(1,p 0x74e5a8eae5a0e29061482913c618830c2),(1,p 0x74e5a8cae520e290610828f2c518828c2),(7,p 0x74e5a8caa520e250610828f2c518828c2),(5,p 0x2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step25908 : Forces 15 137 13 [1,3,0,0,9,0,8,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25909 : Forces 15 137 13 [1,3,12,0,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25910 : Forces 15 137 13 [1,3,0,12,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step25911 : Forces 15 137 13 [1,3,0,0,9,12,8,11,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a325a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step25912 : Forces 15 137 13 [1,3,0,0,9,0,8,11,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25913 : Forces 15 137 13 [1,3,0,0,9,0,8,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14604 : Forces 15 137 12 [1,3,0,0,9,0,8,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25909⟩, step25910⟩, True.intro⟩, step25911⟩, True.intro⟩, True.intro⟩, step25912⟩, True.intro⟩, step25913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14605 : Forces 15 137 12 [1,3,0,0,9,0,8,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14606 : Forces 15 137 12 [1,3,0,0,9,0,8,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6273 : Forces 15 137 11 [1,3,0,0,9,0,8,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14601⟩, step14602⟩, True.intro⟩, step14603⟩, True.intro⟩, step14604⟩, step14605⟩, True.intro⟩, step14606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2601 : Forces 15 137 10 [1,3,0,0,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6267⟩, step6268⟩, True.intro⟩, step6269⟩, True.intro⟩, step6270⟩, step6271⟩, True.intro⟩, step6272⟩, step6273⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
