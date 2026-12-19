import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3260 : Forces 15 137 11 [1,3,0,0,5,0,7,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7844 : Forces 15 137 12 [1,3,10,0,5,0,7,0,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step7845 : Forces 15 137 12 [1,3,10,11,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step7846 : Forces 15 137 12 [1,3,10,0,5,11,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xebae98a495290712830941478e41872083902),(6,p 0x195ca5284210)] ?_
  decide +kernel

theorem step7847 : Forces 15 137 12 [1,3,10,0,5,0,7,11,9,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xebac96a48a520528e44831468a41852082902),(2,p 0x195ca528318c)] ?_
  decide +kernel

theorem step16934 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step16935 : Forces 15 137 13 [1,3,10,12,5,0,7,0,9,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step16936 : Forces 15 137 13 [1,3,10,0,5,12,7,0,9,11,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d396a1cb4972d0714830941478e41872083902),(1,p 0x75d396a1cb497290714830941478c41852082902),(1,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step16937 : Forces 15 137 13 [1,3,10,0,5,0,7,12,9,11,0,0,6,2] [] Required := by
  refine priced 9998 [(625,p 0x3ae9cb50c5a45ad04c931478c41852082902),(312,p 0x1d74c5a85ad244831468a41852082902),(313,p 0x3a5ad63c63142108),(625,p 0x325ad6)] ?_
  decide +kernel

theorem step16938 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,11,12,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step16939 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,11,0,12,6,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step7848 : Forces 15 137 12 [1,3,10,0,5,0,7,0,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step16934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16935⟩, True.intro⟩, step16936⟩, True.intro⟩, step16937⟩, True.intro⟩, True.intro⟩, step16938⟩, step16939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16940 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16941 : Forces 15 137 13 [1,3,10,12,5,0,7,0,9,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step16942 : Forces 15 137 13 [1,3,10,0,5,12,7,0,9,0,11,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x74e62ce9ca4972d0714830941478e41872083902),(1,p 0x74e62ce96a495290712830841478c41852082902),(1,p 0x3a73165ca524992838841858a41842082102),(6,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step16943 : Forces 15 137 13 [1,3,10,0,5,0,7,12,9,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e62cc96a48a520528e4c831468a41852082902),(1,p 0x18c60a528318c),(1,p 0xc6305294)] ?_
  decide +kernel

theorem step16944 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,12,11,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step16945 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,0,11,12,6,2] [] Required := by
  refine priced 10002 [(286,p 0x1d31492a520e44831468a41852082902),(571,p 0x192d49264a0e3c731458a41842082102),(1143,p 0x5ca524992838f1cc5162106),(286,p 0x17294926420e3c73142908)] ?_
  decide +kernel

theorem step7849 : Forces 15 137 12 [1,3,10,0,5,0,7,0,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step16940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16941⟩, True.intro⟩, step16942⟩, True.intro⟩, step16943⟩, True.intro⟩, step16944⟩, True.intro⟩, step16945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16946 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16947 : Forces 15 137 13 [1,3,10,12,5,0,7,0,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 11 13 17 ?_
  decide +kernel

theorem step16948 : Forces 15 137 13 [1,3,10,0,5,12,7,0,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step16949 : Forces 15 137 13 [1,3,10,0,5,0,7,12,9,0,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step38418 : Forces 15 137 16 [1,3,10,0,5,0,7,0,9,12,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step38419 : Forces 15 137 16 [1,3,10,15,5,0,7,0,9,12,0,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c99062873103186),(2,p 0x3a5ad42d692a4a0e4473143188),(2,p 0x16b59321071e318a)] ?_
  decide +kernel

theorem step38420 : Forces 15 137 16 [1,3,10,0,5,15,7,0,9,12,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step38421 : Forces 15 137 16 [1,3,10,0,5,0,7,15,9,12,0,11,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x74d5a85ad244831468a41852082902),(526,p 0x5ad63c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step38422 : Forces 15 137 16 [1,3,10,0,5,0,7,0,9,12,15,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step35148 : Forces 15 137 15 [1,3,10,0,5,0,7,0,9,12,0,11,6,2] [] Required := by
  refine splitGap ?_ step38418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38419⟩, True.intro⟩, step38420⟩, True.intro⟩, step38421⟩, True.intro⟩, True.intro⟩, step38422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28543 : Forces 15 137 14 [1,3,10,0,5,0,7,0,9,12,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step35148
  decide +kernel

theorem step16950 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,12,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step28543
  decide +kernel

theorem step16951 : Forces 15 137 13 [1,3,10,0,5,0,7,0,9,0,12,11,6,2] [] Required := by
  refine priced 10002 [(286,p 0x1d31492a520e44831468a41852082902),(571,p 0x192d49264a0e3c731458a41842082102),(1143,p 0x5ca524992838f1cc5162106),(286,p 0x17294926420e3c73142908)] ?_
  decide +kernel

theorem step7850 : Forces 15 137 12 [1,3,10,0,5,0,7,0,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step16946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16947⟩, True.intro⟩, step16948⟩, True.intro⟩, step16949⟩, True.intro⟩, step16950⟩, step16951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3261 : Forces 15 137 11 [1,3,10,0,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step7844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7845⟩, True.intro⟩, step7846⟩, True.intro⟩, step7847⟩, True.intro⟩, step7848⟩, step7849⟩, step7850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3262 : Forces 15 137 11 [1,3,0,10,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1d75d31492e520e4c8314398834518828c2),(139,p 0x1d75729492a4a0e44831439882c518828c2),(139,p 0xeaea94a49321071e318a1c318818c2),(278,p 0xc6304210)] ?_
  decide +kernel

theorem step3263 : Forces 15 137 11 [1,3,0,0,5,10,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1d75d39492e5a0e29061482913c718838c2),(238,p 0x75b5ca524990838b1c318818c2),(476,p 0x7595ca524990838b1c318818c2),(239,p 0x1d64a528990838b1c318818c2)] ?_
  decide +kernel

theorem step3264 : Forces 15 137 11 [1,3,0,0,5,0,7,10,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(659,p 0x1d75d314916a40a51c992628f2c518828c2),(110,p 0x1d7592d4914a40a51c990628d2c518828c2),(110,p 0x1d7592d4914a40a51c890628d2c518828c2),(110,p 0xebac96a48a520890628d2c518828c2),(110,p 0x75954a52478c628b1c318818c2),(110,p 0x75754a52478c62891c318818c2),(110,p 0x1d5ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step7851 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16952 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step16953 : Forces 15 137 13 [1,3,11,12,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step16954 : Forces 15 137 13 [1,3,11,0,5,12,7,0,9,10,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step16955 : Forces 15 137 13 [1,3,11,0,5,0,7,12,9,10,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step16956 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,10,12,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step28544 : Forces 15 137 14 [1,3,11,0,5,0,7,0,9,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28545 : Forces 15 137 14 [1,3,11,13,5,0,7,0,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 11 13 18 ?_
  decide +kernel

theorem step28546 : Forces 15 137 14 [1,3,11,0,5,13,7,0,9,10,0,12,6,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step28547 : Forces 15 137 14 [1,3,11,0,5,0,7,13,9,10,0,12,6,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step28548 : Forces 15 137 14 [1,3,11,0,5,0,7,0,9,10,13,12,6,2] [] Required := by
  refine priced 9997 [(208,p 0x2e5a0e54931478e41862083102),(209,p 0x2e5a0e54931478e41852082902),(416,p 0x2e5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step16957 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step28544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28545⟩, True.intro⟩, step28546⟩, True.intro⟩, step28547⟩, True.intro⟩, True.intro⟩, step28548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7852 : Forces 15 137 12 [1,3,11,0,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step16952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16953⟩, True.intro⟩, step16954⟩, True.intro⟩, step16955⟩, True.intro⟩, True.intro⟩, step16956⟩, step16957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7853 : Forces 15 137 12 [1,3,0,11,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 99 [(5,p 0xeba72d439692e520e4c9314398834518828c2),(3,p 0xeba62d42d692a520e4c831439882c518828c2),(1,p 0xeba5ad42d692a520e4c731439882c518828c2),(1,p 0xeba5ad42d692a4a0e44731431882c518828c2),(1,p 0xe96b59321071e318a24318818c2)] ?_
  decide +kernel

theorem step7854 : Forces 15 137 12 [1,3,0,0,5,11,7,0,9,10,0,0,6,2] [] Required := by
  refine priced 10000 [(65,p 0xeba72d43969365a0e29061482913c618830c2),(65,p 0xeba72d439692e520e29061482913c618830c2),(65,p 0xeba72d439692e520e290614829134618830c2),(519,p 0xeba72d431692e520e250610828f34518828c2),(130,p 0x1d5cb5a8990838b1c318818c2),(520,p 0x1d5cb5a8890838b1c318818c2),(130,p 0x1d5cb5a889083891c318818c2)] ?_
  decide +kernel

theorem step7855 : Forces 15 137 12 [1,3,0,0,5,0,7,11,9,10,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step7856 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,10,11,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc58e62863125ca41c990628f34518828c2),(417,p 0x3a63164c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7857 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3265 : Forces 15 137 11 [1,3,0,0,5,0,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step7851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7852⟩, step7853⟩, True.intro⟩, step7854⟩, True.intro⟩, step7855⟩, True.intro⟩, True.intro⟩, step7856⟩, step7857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7858 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16958 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16959 : Forces 15 137 13 [1,3,11,12,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step16960 : Forces 15 137 13 [1,3,11,0,5,12,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(133,p 0x74e62ce98a497290712830941478e41862083102),(667,p 0x74e62ce98a497290712830941478c41852082902),(400,p 0x1d358b2e52924c841c2908)] ?_
  decide +kernel

theorem step16961 : Forces 15 137 13 [1,3,11,0,5,0,7,12,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ce98a48b520528e4c931478a41852082902),(286,p 0x3a731664b52452904c831468a41852082902),(143,p 0x1d398b2e52923c73142908)] ?_
  decide +kernel

theorem step16962 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,12,10,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step16963 : Forces 15 137 13 [1,3,11,0,5,0,7,0,9,0,10,12,6,2] [] Required := by
  refine priced 10002 [(286,p 0x1d31492a520e44831468a41852082902),(571,p 0x192d49264a0e3c731458a41842082102),(1143,p 0x5ca524992838f1cc5162106),(286,p 0x17294926420e3c73142908)] ?_
  decide +kernel

theorem step7859 : Forces 15 137 12 [1,3,11,0,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step16958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16959⟩, True.intro⟩, step16960⟩, True.intro⟩, step16961⟩, True.intro⟩, step16962⟩, True.intro⟩, step16963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7860 : Forces 15 137 12 [1,3,0,11,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 99 [(5,p 0xe9cc59d39492e520e4c9314398834518828c2),(3,p 0xe9cc5992d492a520e4c831439882c518828c2),(1,p 0xe9cc5972d492a520e4c731439882c518828c2),(1,p 0xe9cc5972d492a4a0e44731431882c518828c2),(1,p 0xe630a94a49321071e318a24318818c2)] ?_
  decide +kernel

theorem step7861 : Forces 15 137 12 [1,3,0,0,5,11,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 5002 [(59,p 0xe9cc59d31492e520e250612828f34618830c2),(294,p 0xe9cc59d31492e520e250612828f34518828c2),(59,p 0xe9cc59d31492a520e250612828f34518828c2),(176,p 0x3a6b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step7862 : Forces 15 137 12 [1,3,0,0,5,0,7,11,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(712,p 0xe9cc59d314916a40a51c992628f2c518828c2),(135,p 0xe9cc5992d4914a40a51c992628f2c518828c2),(102,p 0x74e62cc96a48a520890628d2c518828c2),(204,p 0x3a73165ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step7863 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,11,10,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc58e62863125ca41c990628f34518828c2),(417,p 0x3a63164c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7864 : Forces 15 137 12 [1,3,0,0,5,0,7,0,9,0,10,11,6,2] [] Required := by
  refine priced 10001 [(714,p 0x3a62925ca41c990628f34518828c2),(179,p 0x2e52924c941c78e628b2c418820c2),(536,p 0x2e52924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3266 : Forces 15 137 11 [1,3,0,0,5,0,7,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step7858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7859⟩, step7860⟩, True.intro⟩, step7861⟩, True.intro⟩, step7862⟩, True.intro⟩, step7863⟩, True.intro⟩, step7864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3267 : Forces 15 137 11 [1,3,0,0,5,0,7,0,9,0,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1771 : Forces 15 137 10 [1,3,0,0,5,0,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3261⟩, step3262⟩, True.intro⟩, step3263⟩, True.intro⟩, step3264⟩, True.intro⟩, step3265⟩, step3266⟩, step3267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3268 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7865 : Forces 15 137 12 [1,3,10,0,5,0,7,0,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step7866 : Forces 15 137 12 [1,3,10,11,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step7867 : Forces 15 137 12 [1,3,10,0,5,11,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(65,p 0xeba72d475b2d0714830a41488e41862083102),(65,p 0xeba72d4757290714830a41488e41862083102),(65,p 0xeba72d4757290714830a41488c41862083102),(519,p 0xeba72d4657290712830841478c41852082902),(130,p 0x3ab96b5154c841c2908),(520,p 0x3ab96b51544841c2908),(130,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step7868 : Forces 15 137 12 [1,3,10,0,5,0,7,11,0,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xeba62d45ca4a0524e44831468a41852082902),(2,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step16964 : Forces 15 137 13 [1,3,10,0,5,0,7,0,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step16965 : Forces 15 137 13 [1,3,10,12,5,0,7,0,11,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step16966 : Forces 15 137 13 [1,3,10,0,5,12,7,0,11,9,0,0,6,2] [] Required := by
  refine priced 9999 [(43,p 0x75d396a1cb4972d0714830a41478e41862083102),(86,p 0x75d396a1cb497290714830841478e41862083102),(431,p 0x75d396a18b497290712830841478c41852082902),(259,p 0x75d396a16b495290712830841478c41852082902),(603,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step16967 : Forces 15 137 13 [1,3,10,0,5,0,7,12,11,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d74c5a85ad244831468a41852082902),(2,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step16968 : Forces 15 137 13 [1,3,10,0,5,0,7,0,11,9,12,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step16969 : Forces 15 137 13 [1,3,10,0,5,0,7,0,11,9,0,12,6,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step7869 : Forces 15 137 12 [1,3,10,0,5,0,7,0,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step16964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16965⟩, True.intro⟩, step16966⟩, True.intro⟩, step16967⟩, True.intro⟩, True.intro⟩, step16968⟩, step16969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7870 : Forces 15 137 12 [1,3,10,0,5,0,7,0,0,9,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628cae520e4c831478c41852082902),(434,p 0xe630aa6420e3c63142108)] ?_
  decide +kernel

theorem step7871 : Forces 15 137 12 [1,3,10,0,5,0,7,0,0,9,0,11,6,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e44831478a41852082902),(476,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa6420e3c63142108),(476,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step3269 : Forces 15 137 11 [1,3,10,0,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step7865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7866⟩, True.intro⟩, step7867⟩, True.intro⟩, step7868⟩, step7869⟩, True.intro⟩, step7870⟩, step7871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3270 : Forces 15 137 11 [1,3,0,10,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step3271 : Forces 15 137 11 [1,3,0,0,5,10,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3272 : Forces 15 137 11 [1,3,0,0,5,0,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(482,p 0x1d74e5a8c96940a49c992628f2c518828c2),(241,p 0x1d74e5a8b94940a49c990628f2c518828c2),(241,p 0x1d74d5a8b94940a49c890628d2c518828c2),(241,p 0xeae5ad45494a078e628b1c318818c2),(120,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step7872 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16970 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step16971 : Forces 15 137 13 [1,3,11,12,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step16972 : Forces 15 137 13 [1,3,11,0,5,12,7,0,10,9,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step16973 : Forces 15 137 13 [1,3,11,0,5,0,7,12,10,9,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step16974 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,9,12,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step28549 : Forces 15 137 14 [1,3,11,0,5,0,7,0,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28550 : Forces 15 137 14 [1,3,11,13,5,0,7,0,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 11 13 18 ?_
  decide +kernel

theorem step28551 : Forces 15 137 14 [1,3,11,0,5,13,7,0,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step28552 : Forces 15 137 14 [1,3,11,0,5,0,7,13,10,9,0,12,6,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step28553 : Forces 15 137 14 [1,3,11,0,5,0,7,0,10,9,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step16975 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step28549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28550⟩, True.intro⟩, step28551⟩, True.intro⟩, step28552⟩, True.intro⟩, True.intro⟩, step28553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7873 : Forces 15 137 12 [1,3,11,0,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step16970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16971⟩, True.intro⟩, step16972⟩, True.intro⟩, step16973⟩, True.intro⟩, True.intro⟩, step16974⟩, step16975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7874 : Forces 15 137 12 [1,3,0,11,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 99 [(5,p 0xeba72d439692e520e4c9314398834518828c2),(3,p 0xeba62d42d692a520e4c831439882c518828c2),(1,p 0xeba5ad42d692a520e4c731439882c518828c2),(1,p 0xeba5ad42d692a4a0e44731431882c518828c2),(1,p 0xe96b59321071e318a24318818c2)] ?_
  decide +kernel

theorem step7875 : Forces 15 137 12 [1,3,0,0,5,11,7,0,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(65,p 0xeba72d43969365a0e29061482913c618830c2),(65,p 0xeba72d439692e520e29061482913c618830c2),(65,p 0xeba72d439692e520e290614829134618830c2),(519,p 0xeba72d431692e520e250610828f34518828c2),(130,p 0x1d5cb5a8990838b1c318818c2),(520,p 0x1d5cb5a8890838b1c318818c2),(130,p 0x1d5cb5a889083891c318818c2)] ?_
  decide +kernel

theorem step7876 : Forces 15 137 12 [1,3,0,0,5,0,7,11,10,9,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step7877 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,9,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e62863125ca41c990628f34518828c2),(434,p 0x73184c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7878 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3273 : Forces 15 137 11 [1,3,0,0,5,0,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step7872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7873⟩, step7874⟩, True.intro⟩, step7875⟩, True.intro⟩, step7876⟩, True.intro⟩, True.intro⟩, step7877⟩, step7878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3274 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,9,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3275 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step1772 : Forces 15 137 10 [1,3,0,0,5,0,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3269⟩, step3270⟩, True.intro⟩, step3271⟩, True.intro⟩, step3272⟩, step3273⟩, True.intro⟩, step3274⟩, step3275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3276 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3277 : Forces 15 137 11 [1,3,10,0,5,0,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b3acae520e4c831478c41852082902),(1,p 0x1d398b32baa4a0e44831468a41852082902),(3,p 0x18c6154c8420318c)] ?_
  decide +kernel

theorem step3278 : Forces 15 137 11 [1,3,0,10,5,0,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b2ebaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step3279 : Forces 15 137 11 [1,3,0,0,5,10,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(139,p 0x1d398b3aeb25a0e29061482913c718838c2),(139,p 0x1d398b3aeae5a0e290612828f3c718838c2),(416,p 0x1d398b3abae520e250612828f34518828c2),(417,p 0x74e62cbaa990838b1c318818c2),(139,p 0xd630aa642101c318818c2)] ?_
  decide +kernel

theorem step3280 : Forces 15 137 11 [1,3,0,0,5,0,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(800,p 0x1d398b3ab96940a49c992628f2c518828c2),(133,p 0x1d398b3ab94940a49c890628d2c518828c2),(267,p 0x1d398b2ea92940949c78e628b24318818c2)] ?_
  decide +kernel

theorem step7879 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16976 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16977 : Forces 15 137 13 [1,3,11,12,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step16978 : Forces 15 137 13 [1,3,11,0,5,12,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(133,p 0x74e62ce98a497290712830941478e41862083102),(667,p 0x74e62ce98a497290712830941478c41852082902),(400,p 0x1d358b2e52924c841c2908)] ?_
  decide +kernel

theorem step16979 : Forces 15 137 13 [1,3,11,0,5,0,7,12,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ce98a48b520528e4c931478a41852082902),(286,p 0x3a731664b52452904c831468a41852082902),(143,p 0x1d398b2e52923c73142908)] ?_
  decide +kernel

theorem step16980 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,12,9,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step16981 : Forces 15 137 13 [1,3,11,0,5,0,7,0,10,0,9,12,6,2] [] Required := by
  refine priced 10002 [(286,p 0x1d31492a520e44831468a41852082902),(571,p 0x192d49264a0e3c731458a41842082102),(1143,p 0x5ca524992838f1cc5162106),(286,p 0x17294926420e3c73142908)] ?_
  decide +kernel

theorem step7880 : Forces 15 137 12 [1,3,11,0,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step16976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16977⟩, True.intro⟩, step16978⟩, True.intro⟩, step16979⟩, True.intro⟩, step16980⟩, True.intro⟩, step16981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7881 : Forces 15 137 12 [1,3,0,11,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 99 [(5,p 0xe9cc59d39492e520e4c9314398834518828c2),(3,p 0xe9cc5992d492a520e4c831439882c518828c2),(1,p 0xe9cc5972d492a520e4c731439882c518828c2),(1,p 0xe9cc5972d492a4a0e44731431882c518828c2),(1,p 0xe630a94a49321071e318a24318818c2)] ?_
  decide +kernel

theorem step7882 : Forces 15 137 12 [1,3,0,0,5,11,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 5002 [(59,p 0xe9cc59d31492e520e250612828f34618830c2),(294,p 0xe9cc59d31492e520e250612828f34518828c2),(59,p 0xe9cc59d31492a520e250612828f34518828c2),(176,p 0x3a6b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step7883 : Forces 15 137 12 [1,3,0,0,5,0,7,11,10,0,9,0,6,2] [] Required := by
  refine priced 10003 [(712,p 0xe9cc59d314916a40a51c992628f2c518828c2),(135,p 0xe9cc5992d4914a40a51c992628f2c518828c2),(102,p 0x74e62cc96a48a520890628d2c518828c2),(204,p 0x3a73165ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step7884 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,11,9,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc58e62863125ca41c990628f34518828c2),(417,p 0x3a63164c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7885 : Forces 15 137 12 [1,3,0,0,5,0,7,0,10,0,9,11,6,2] [] Required := by
  refine priced 10001 [(714,p 0x3a62925ca41c990628f34518828c2),(179,p 0x2e52924c941c78e628b2c418820c2),(536,p 0x2e52924c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3281 : Forces 15 137 11 [1,3,0,0,5,0,7,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step7879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7880⟩, step7881⟩, True.intro⟩, step7882⟩, True.intro⟩, step7883⟩, True.intro⟩, step7884⟩, True.intro⟩, step7885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3282 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,10,9,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3283 : Forces 15 137 11 [1,3,0,0,5,0,7,0,0,0,9,10,6,2] [] Required := by
  refine priced 10001 [(909,p 0x75954a41c990628f2c518828c2),(182,p 0x5554c941c88e628b24318818c2),(182,p 0x5554c841c78c62891c318818c2),(182,p 0x154d121070e63091c318818c2)] ?_
  decide +kernel

theorem step1773 : Forces 15 137 10 [1,3,0,0,5,0,7,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step3276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3277⟩, step3278⟩, True.intro⟩, step3279⟩, True.intro⟩, step3280⟩, step3281⟩, step3282⟩, True.intro⟩, step3283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1774 : Forces 15 137 10 [1,3,0,0,5,0,7,0,0,0,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure15L137
