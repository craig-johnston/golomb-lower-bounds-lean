import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4762 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10547 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step10548 : Forces 15 137 12 [1,3,10,11,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step10549 : Forces 15 137 12 [1,3,10,0,6,11,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xeba72d4657290712830941478c41862083102),(715,p 0x3ab96b51544841c2108),(714,p 0x192d6b264210)] ?_
  decide +kernel

theorem step19936 : Forces 15 137 13 [1,3,10,0,6,0,9,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19937 : Forces 15 137 13 [1,3,10,12,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19938 : Forces 15 137 13 [1,3,10,0,6,12,9,11,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x75d396a2e5a50292712930949478c41862083102),(715,p 0xd96b5894a42108),(2142,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step19939 : Forces 15 137 13 [1,3,10,0,6,0,9,11,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19940 : Forces 15 137 13 [1,3,10,0,6,0,9,11,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step19941 : Forces 15 137 13 [1,3,10,0,6,0,9,11,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step10550 : Forces 15 137 12 [1,3,10,0,6,0,9,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19937⟩, True.intro⟩, step19938⟩, True.intro⟩, True.intro⟩, step19939⟩, True.intro⟩, step19940⟩, step19941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19942 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19943 : Forces 15 137 13 [1,3,10,12,6,0,9,0,11,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19944 : Forces 15 137 13 [1,3,10,0,6,12,9,0,11,8,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a1cb4972d0714830a41478e41872083902),(1,p 0xeae5ad44c841c2108),(1,p 0x1d5cb5a84210),(1,p 0x74b5ac4210)] ?_
  decide +kernel

theorem step38832 : Forces 15 137 16 [1,3,10,0,6,0,9,12,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38833 : Forces 15 137 16 [1,3,10,15,6,0,9,12,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step38834 : Forces 15 137 16 [1,3,10,0,6,15,9,12,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step38835 : Forces 15 137 16 [1,3,10,0,6,0,9,12,11,8,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step40678 : Forces 15 137 17 [1,3,10,0,6,0,9,12,11,8,0,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c831478c41852082902),(2,p 0x74b5a85ad244731468841842082102),(2,p 0x5ad63c63142108)] ?_
  decide +kernel

theorem step40679 : Forces 15 137 17 [1,3,10,16,6,0,9,12,11,8,0,15,5,2] [] Required := by
  refine collision 3 5 11 14 22 ?_
  decide +kernel

theorem step40680 : Forces 15 137 17 [1,3,10,0,6,16,9,12,11,8,0,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step40681 : Forces 15 137 17 [1,3,10,0,6,0,9,12,11,8,16,15,5,2] [] Required := by
  refine collision 7 10 10 12 31 ?_
  decide +kernel

theorem step38836 : Forces 15 137 16 [1,3,10,0,6,0,9,12,11,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step40678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40679⟩, True.intro⟩, step40680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36021 : Forces 15 137 15 [1,3,10,0,6,0,9,12,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38833⟩, True.intro⟩, step38834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38835⟩, step38836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30042 : Forces 15 137 14 [1,3,10,0,6,0,9,12,11,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step36021
  decide +kernel

theorem step19945 : Forces 15 137 13 [1,3,10,0,6,0,9,12,11,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step30042
  decide +kernel

theorem step19946 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,8,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19947 : Forces 15 137 13 [1,3,10,0,6,0,9,0,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10551 : Forces 15 137 12 [1,3,10,0,6,0,9,0,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19943⟩, True.intro⟩, step19944⟩, True.intro⟩, step19945⟩, True.intro⟩, True.intro⟩, step19946⟩, step19947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10552 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,8,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step10553 : Forces 15 137 12 [1,3,10,0,6,0,9,0,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa2420e3c63142108),(476,p 0xb5acaa2420e3463142108),(476,p 0x2d6b2a42103463142108)] ?_
  decide +kernel

theorem step4763 : Forces 15 137 11 [1,3,10,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10548⟩, True.intro⟩, step10549⟩, True.intro⟩, step10550⟩, step10551⟩, True.intro⟩, step10552⟩, step10553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4764 : Forces 15 137 11 [1,3,0,10,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step4765 : Forces 15 137 11 [1,3,0,0,6,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(163,p 0x1d74e5a8eae5a0e29061482913c718838c2),(81,p 0x1d74e5a8cae520e29061282913c618830c2),(406,p 0x1d74e5a8cae520e250610828f34518828c2),(732,p 0x7592d6a2a990838b1c318818c2),(81,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step10554 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19948 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step19949 : Forces 15 137 13 [1,3,11,12,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step19950 : Forces 15 137 13 [1,3,11,0,6,12,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step30043 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step30044 : Forces 15 137 14 [1,3,11,13,6,0,9,10,12,8,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step30045 : Forces 15 137 14 [1,3,11,0,6,13,9,10,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30046 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,8,13,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step30047 : Forces 15 137 14 [1,3,11,0,6,0,9,10,12,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step19951 : Forces 15 137 13 [1,3,11,0,6,0,9,10,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30044⟩, True.intro⟩, step30045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30046⟩, step30047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19952 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step19953 : Forces 15 137 13 [1,3,11,0,6,0,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10555 : Forces 15 137 12 [1,3,11,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19949⟩, True.intro⟩, step19950⟩, True.intro⟩, True.intro⟩, step19951⟩, True.intro⟩, step19952⟩, step19953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10556 : Forces 15 137 12 [1,3,0,11,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0524e4c8314398834518828c2),(434,p 0xe96b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step10557 : Forces 15 137 12 [1,3,0,0,6,11,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a2e5a50292712930f2c518828c2),(834,p 0x1d5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10558 : Forces 15 137 12 [1,3,0,0,6,0,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10559 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step19954 : Forces 15 137 13 [1,3,0,0,6,0,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19955 : Forces 15 137 13 [1,3,12,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19956 : Forces 15 137 13 [1,3,0,12,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19957 : Forces 15 137 13 [1,3,0,0,6,12,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19958 : Forces 15 137 13 [1,3,0,0,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19959 : Forces 15 137 13 [1,3,0,0,6,0,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step10560 : Forces 15 137 12 [1,3,0,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19955⟩, step19956⟩, True.intro⟩, step19957⟩, True.intro⟩, True.intro⟩, step19958⟩, True.intro⟩, step19959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4766 : Forces 15 137 11 [1,3,0,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10555⟩, step10556⟩, True.intro⟩, step10557⟩, True.intro⟩, True.intro⟩, step10558⟩, True.intro⟩, step10559⟩, step10560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10561 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19960 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19961 : Forces 15 137 13 [1,3,11,12,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19962 : Forces 15 137 13 [1,3,11,0,6,12,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step30048 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step30049 : Forces 15 137 14 [1,3,11,13,6,0,9,12,10,8,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step30050 : Forces 15 137 14 [1,3,11,0,6,13,9,12,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step30051 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,8,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step30052 : Forces 15 137 14 [1,3,11,0,6,0,9,12,10,8,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step19963 : Forces 15 137 13 [1,3,11,0,6,0,9,12,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30049⟩, True.intro⟩, step30050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30051⟩, step30052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19964 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,8,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19965 : Forces 15 137 13 [1,3,11,0,6,0,9,0,10,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step10562 : Forces 15 137 12 [1,3,11,0,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19961⟩, True.intro⟩, step19962⟩, True.intro⟩, step19963⟩, True.intro⟩, True.intro⟩, step19964⟩, step19965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10563 : Forces 15 137 12 [1,3,0,11,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d431692e520e4c8314398834518828c2),(434,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step10564 : Forces 15 137 12 [1,3,0,0,6,11,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d439692e5a0e29061282913c718838c2),(5,p 0xeba72d439692e5a0e290612828f34618830c2),(1,p 0xeba72d439692e520e290612828f34618830c2),(2,p 0x74b5ac990838b1c318818c2),(1,p 0x74b5ac99083891c318818c2),(2,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step19966 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step30053 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step30054 : Forces 15 137 14 [1,3,12,13,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step30055 : Forces 15 137 14 [1,3,12,0,6,13,9,11,10,8,0,0,5,2] [] Required := by
  refine priced 9996 [(650,p 0xeba72d4396916b40b59c78e41862083102),(163,p 0x7572d6a122106),(569,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step30056 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,8,13,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step30057 : Forces 15 137 14 [1,3,12,0,6,0,9,11,10,8,0,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19967 : Forces 15 137 13 [1,3,12,0,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step30053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30054⟩, True.intro⟩, step30055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30056⟩, step30057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19968 : Forces 15 137 13 [1,3,0,12,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19969 : Forces 15 137 13 [1,3,0,0,6,12,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step19970 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step19971 : Forces 15 137 13 [1,3,0,0,6,0,9,11,10,8,0,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step10565 : Forces 15 137 12 [1,3,0,0,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19967⟩, step19968⟩, True.intro⟩, step19969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19970⟩, step19971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10566 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,8,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10567 : Forces 15 137 12 [1,3,0,0,6,0,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4767 : Forces 15 137 11 [1,3,0,0,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10562⟩, step10563⟩, True.intro⟩, step10564⟩, True.intro⟩, step10565⟩, True.intro⟩, True.intro⟩, step10566⟩, step10567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4768 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b1cc5195ca41c990628f34518828c2),(645,p 0x1d398b1cc5195ca41c990628f2c518828c2),(322,p 0x18c61321081e318a1c318818c2)] ?_
  decide +kernel

theorem step10568 : Forces 15 137 12 [1,3,0,0,6,0,9,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10569 : Forces 15 137 12 [1,3,11,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10570 : Forces 15 137 12 [1,3,0,11,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10571 : Forces 15 137 12 [1,3,0,0,6,11,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step19972 : Forces 15 137 13 [1,3,0,0,6,0,9,11,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step19973 : Forces 15 137 13 [1,3,12,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19974 : Forces 15 137 13 [1,3,0,12,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0524e4c8314398834518828c2),(434,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step19975 : Forces 15 137 13 [1,3,0,0,6,12,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(128,p 0x3a72d474c4a05a4e292614929134618830c2),(641,p 0x1d396a2e5250292712930f2c518828c2),(705,p 0x64b5a8a92940b1c318818c2),(193,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step19976 : Forces 15 137 13 [1,3,0,0,6,0,9,11,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19977 : Forces 15 137 13 [1,3,0,0,6,0,9,11,0,8,12,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step10572 : Forces 15 137 12 [1,3,0,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19973⟩, step19974⟩, True.intro⟩, step19975⟩, True.intro⟩, True.intro⟩, step19976⟩, True.intro⟩, step19977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19978 : Forces 15 137 13 [1,3,0,0,6,0,9,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19979 : Forces 15 137 13 [1,3,12,0,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19980 : Forces 15 137 13 [1,3,0,12,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19981 : Forces 15 137 13 [1,3,0,0,6,12,9,0,11,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step19982 : Forces 15 137 13 [1,3,0,0,6,0,9,12,11,8,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19983 : Forces 15 137 13 [1,3,0,0,6,0,9,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10573 : Forces 15 137 12 [1,3,0,0,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19979⟩, step19980⟩, True.intro⟩, step19981⟩, True.intro⟩, step19982⟩, True.intro⟩, True.intro⟩, step19983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10574 : Forces 15 137 12 [1,3,0,0,6,0,9,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c990628f34518828c2),(2,p 0x1754941c88e628d24418820c2),(2,p 0x154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step4769 : Forces 15 137 11 [1,3,0,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step10568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10569⟩, step10570⟩, True.intro⟩, step10571⟩, True.intro⟩, step10572⟩, step10573⟩, True.intro⟩, step10574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2278 : Forces 15 137 10 [1,3,0,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4763⟩, step4764⟩, True.intro⟩, step4765⟩, True.intro⟩, step4766⟩, step4767⟩, True.intro⟩, step4768⟩, step4769⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
