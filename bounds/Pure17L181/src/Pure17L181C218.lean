import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17869 : Forces 17 181 12 [1,3,0,0,6,0,8,0,10,9,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d264b41ca92628f34618830c2),(4,p 0x2186184d5a862d25cb41ca90628f34618830c2),(12,p 0x2186174d5a862d25ca41c990628f34518828c2),(8,p 0x2185b64c5a85ad254941c88e628b24418820c2),(4,p 0x10b6cb25ad444841c78c62891c318818c2),(2,p 0x42db25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step36022 : Forces 17 181 13 [1,3,11,0,6,0,8,0,10,9,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step36023 : Forces 17 181 13 [1,3,11,12,6,0,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step36024 : Forces 17 181 13 [1,3,11,0,6,12,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(217,p 0x861861356a1ab4992d0714830a41478e41872083902),(218,p 0x861861356a18b4992d0714830941478c41862083102),(217,p 0x86185d356a18b4972d0714830941478c41862083102),(435,p 0x42db2b96b5084202108),(435,p 0x10b6c96b5884202108)] ?_
  decide +kernel

theorem step36025 : Forces 17 181 13 [1,3,11,0,6,0,8,12,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x86185b356a18b48b5a05ace54931468a41852082902),(477,p 0x10b6c96b5863182108)] ?_
  decide +kernel

theorem step59086 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,12,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step59087 : Forces 17 181 14 [1,3,11,13,6,0,8,0,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59088 : Forces 17 181 14 [1,3,11,0,6,13,8,0,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59089 : Forces 17 181 14 [1,3,11,0,6,0,8,13,10,9,12,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59090 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,12,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step120881 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,12,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120882 : Forces 17 181 17 [1,3,11,16,6,0,8,0,10,9,12,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step120883 : Forces 17 181 17 [1,3,11,0,6,16,8,0,10,9,12,0,13,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(1,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step120884 : Forces 17 181 17 [1,3,11,0,6,0,8,16,10,9,12,0,13,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step120885 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,12,16,13,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120886 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,12,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step95955 : Forces 17 181 16 [1,3,11,0,6,0,8,0,10,9,12,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step120881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120882⟩, True.intro⟩, step120883⟩, True.intro⟩, step120884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120885⟩, True.intro⟩, step120886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76373 : Forces 17 181 15 [1,3,11,0,6,0,8,0,10,9,12,0,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95955
  decide +kernel

theorem step59091 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,12,0,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76373
  decide +kernel

theorem step59092 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step36026 : Forces 17 181 13 [1,3,11,0,6,0,8,0,10,9,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59087⟩, True.intro⟩, step59088⟩, True.intro⟩, step59089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59090⟩, step59091⟩, step59092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36027 : Forces 17 181 13 [1,3,11,0,6,0,8,0,10,9,0,12,0,0,5,2] [] Required := by
  refine priced 9997 [(339,p 0x86141ac4272d43569325a0e54a31478e41872083902),(56,p 0x86141ac366ad431692e520e4c831468a41852082902),(452,p 0x86141ac3662d431692e520e44831468a41852082902),(283,p 0x2135ad16b588420318c),(169,p 0xe7385ad6)] ?_
  decide +kernel

theorem step59093 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,0,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step59094 : Forces 17 181 14 [1,3,11,13,6,0,8,0,10,9,0,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59095 : Forces 17 181 14 [1,3,11,0,6,13,8,0,10,9,0,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59096 : Forces 17 181 14 [1,3,11,0,6,0,8,13,10,9,0,0,12,0,5,2] [] Required := by
  refine priced 9999 [(76,p 0x42839a85d356a18b48b5a05ace54931478c41852082902),(303,p 0x2141cd42e9ab50c5a45ad054931478c41852082902),(76,p 0x2141cd42e9ab50c5a45ad054931468a41852082902),(378,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(76,p 0x2141cd42d98b50c5a45ad04c831458a41852082902),(227,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step120887 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,13,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120888 : Forces 17 181 17 [1,3,11,16,6,0,8,0,10,9,13,0,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step120889 : Forces 17 181 17 [1,3,11,0,6,16,8,0,10,9,13,0,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step120890 : Forces 17 181 17 [1,3,11,0,6,0,8,16,10,9,13,0,12,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step120891 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,13,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step150770 : Forces 17 181 18 [1,3,11,0,6,0,8,0,10,9,13,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step150771 : Forces 17 181 18 [1,3,11,17,6,0,8,0,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 3 5 13 16 23 ?_
  decide +kernel

theorem step150772 : Forces 17 181 18 [1,3,11,0,6,17,8,0,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step150773 : Forces 17 181 18 [1,3,11,0,6,0,8,17,10,9,13,0,12,16,5,2] [] Required := by
  refine collision 6 9 12 16 35 ?_
  decide +kernel

theorem step150774 : Forces 17 181 18 [1,3,11,0,6,0,8,0,10,9,13,17,12,16,5,2] [] Required := by
  refine priced 9997 [(339,p 0x325a0e54931478e41872083902),(508,p 0x2e520e44831468a41852082902),(678,p 0x8420318c)] ?_
  decide +kernel

theorem step120892 : Forces 17 181 17 [1,3,11,0,6,0,8,0,10,9,13,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step150770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150771⟩, True.intro⟩, step150772⟩, True.intro⟩, step150773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95956 : Forces 17 181 16 [1,3,11,0,6,0,8,0,10,9,13,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step120887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120888⟩, True.intro⟩, step120889⟩, True.intro⟩, step120890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120891⟩, True.intro⟩, step120892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76374 : Forces 17 181 15 [1,3,11,0,6,0,8,0,10,9,13,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95956
  decide +kernel

theorem step59097 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,13,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76374
  decide +kernel

theorem step59098 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,0,13,12,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step59099 : Forces 17 181 14 [1,3,11,0,6,0,8,0,10,9,0,0,12,13,5,2] [] Required := by
  refine priced 9 [(1,p 0xfb662d42d692a520e44731458a41852082902),(1,p 0x195cb5a842103c63142108),(1,p 0xc96b588420318c)] ?_
  decide +kernel

theorem step36028 : Forces 17 181 13 [1,3,11,0,6,0,8,0,10,9,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59094⟩, True.intro⟩, step59095⟩, True.intro⟩, step59096⟩, True.intro⟩, True.intro⟩, step59097⟩, step59098⟩, True.intro⟩, step59099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36029 : Forces 17 181 13 [1,3,11,0,6,0,8,0,10,9,0,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17870 : Forces 17 181 12 [1,3,11,0,6,0,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36023⟩, True.intro⟩, step36024⟩, True.intro⟩, step36025⟩, True.intro⟩, True.intro⟩, step36026⟩, step36027⟩, step36028⟩, step36029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17871 : Forces 17 181 12 [1,3,0,11,6,0,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 10006 [(52,p 0x10c30c26ad43169325a0e54931441883c718838c2),(27,p 0x10c30c26ad43169325a0e549314398834618830c2),(52,p 0x10c30ba6ad431692e5a0e549314398834618830c2),(681,p 0x10c30ba6ad431692e520e4c8314398834518828c2),(52,p 0x10c2db662d431692e520e4c8314398834518828c2),(105,p 0x10c2db262d431692e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step17872 : Forces 17 181 12 [1,3,0,0,6,11,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17873 : Forces 17 181 12 [1,3,0,0,6,0,8,11,10,9,0,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step36030 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59100 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,11,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step59101 : Forces 17 181 14 [1,3,12,13,6,0,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59102 : Forces 17 181 14 [1,3,12,0,6,13,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59103 : Forces 17 181 14 [1,3,12,0,6,0,8,13,10,9,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10c309ac58d62863124c831468c41852082902),(527,p 0x86174d62c631444831468a41852082902),(1052,p 0x1d6cc630318c),(527,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step59104 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,11,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step76375 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,11,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76376 : Forces 17 181 15 [1,3,12,14,6,0,8,0,10,9,11,0,13,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76377 : Forces 17 181 15 [1,3,12,0,6,14,8,0,10,9,11,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76378 : Forces 17 181 15 [1,3,12,0,6,0,8,14,10,9,11,0,13,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76379 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,11,14,13,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76380 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,11,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step59105 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,11,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step76375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76376⟩, True.intro⟩, step76377⟩, True.intro⟩, step76378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76379⟩, True.intro⟩, step76380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59106 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,11,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step36031 : Forces 17 181 13 [1,3,12,0,6,0,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59101⟩, True.intro⟩, step59102⟩, True.intro⟩, step59103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59104⟩, step59105⟩, step59106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36032 : Forces 17 181 13 [1,3,0,12,6,0,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(40,p 0x86185062c6b14358932620e5ca31449883c718838c2),(41,p 0x86184e62c6b1431892e5a0e54931441883c718838c2),(729,p 0x86184e62c6b1431892e520e4c8314398834518828c2),(40,p 0x86174d62c631431892e520e4c8314398834518828c2),(122,p 0x8616cc62c631431892e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step36033 : Forces 17 181 13 [1,3,0,0,6,12,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step36034 : Forces 17 181 13 [1,3,0,0,6,0,8,12,10,9,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step36035 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,11,12,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x86141ac20d58f6a86b5264c41ca9462913c718838c2),(132,p 0x430a0d60e6ac6b5464b41c990628f34518828c2),(263,p 0x430a0d60e6ac6b545ca41c990628f34518828c2),(131,p 0x430a0d60e6ac6b545ca41c990628d2c518828c2),(922,p 0xe73818c6)] ?_
  decide +kernel

theorem step59107 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,11,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76381 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,11,0,12,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76382 : Forces 17 181 15 [1,3,13,14,6,0,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76383 : Forces 17 181 15 [1,3,13,0,6,14,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76384 : Forces 17 181 15 [1,3,13,0,6,0,8,14,10,9,11,0,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76385 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,11,14,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76386 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,11,0,12,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step59108 : Forces 17 181 14 [1,3,13,0,6,0,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step76381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76382⟩, True.intro⟩, step76383⟩, True.intro⟩, step76384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76385⟩, True.intro⟩, step76386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59109 : Forces 17 181 14 [1,3,0,13,6,0,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59110 : Forces 17 181 14 [1,3,0,0,6,13,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59111 : Forces 17 181 14 [1,3,0,0,6,0,8,13,10,9,11,0,12,0,5,2] [] Required := by
  refine priced 10003 [(135,p 0x42839a85062c8314358918c40c61cb9262913c718838c2),(62,p 0x42839a85062c7b14358918c40c61ca92628f3c718838c2),(37,p 0x10a0e6a1418b1ac50c624992628f3c518828c2),(160,p 0x10a0e6a13d8b1ac50c624990628f34518828c2),(258,p 0x10a0e6a1358b18c50c624990628f2c518828c2),(61,p 0x850734d9ac58c62888e628b2c418820c2),(62,p 0x850734d98c58c62888e628b2c418820c2),(172,p 0x850734d98c58c62888e628b24418820c2),(62,p 0x42839a6cc62c78e628b24418820c2),(24,p 0x20e719318b0e63091c318818c2),(123,p 0x20e70c630398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step59112 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,11,13,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59113 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,11,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step36036 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59108⟩, step59109⟩, True.intro⟩, step59110⟩, True.intro⟩, step59111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59112⟩, True.intro⟩, step59113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36037 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,11,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17874 : Forces 17 181 12 [1,3,0,0,6,0,8,0,10,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36031⟩, step36032⟩, True.intro⟩, step36033⟩, True.intro⟩, step36034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36035⟩, step36036⟩, step36037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17875 : Forces 17 181 12 [1,3,0,0,6,0,8,0,10,9,0,11,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x10c283588505a86ad264c41ca9462913c718838c2),(271,p 0x10c2835874d5a862d25ca41c990628f34518828c2),(270,p 0x10c283586cc5a862d25ca41c990628d2c518828c2),(811,p 0xe73818c6)] ?_
  decide +kernel

theorem step36038 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41ca92628f34618830c2),(4,p 0x10a0e6a184d5a862d25cb41ca90628f34618830c2),(12,p 0x10a0e6a174d5a862d25ca41c990628f34518828c2),(8,p 0x10a0e69b64c5a85ad254941c88e628b24418820c2),(4,p 0x10738cb25ad444841c78c62891c318818c2),(2,p 0x41ce325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step59114 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,0,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step59115 : Forces 17 181 14 [1,3,12,13,6,0,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59116 : Forces 17 181 14 [1,3,12,0,6,13,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59117 : Forces 17 181 14 [1,3,12,0,6,0,8,13,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(76,p 0x42839a85d356a18b48b5a05ace54931478c41852082902),(303,p 0x2141cd42e9ab50c5a45ad054931478c41852082902),(76,p 0x2141cd42e9ab50c5a45ad054931468a41852082902),(378,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(76,p 0x2141cd42d98b50c5a45ad04c831458a41852082902),(227,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step76387 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,13,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76388 : Forces 17 181 15 [1,3,12,14,6,0,8,0,10,9,13,0,11,0,5,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step76389 : Forces 17 181 15 [1,3,12,0,6,14,8,0,10,9,13,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step76390 : Forces 17 181 15 [1,3,12,0,6,0,8,14,10,9,13,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step76391 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,13,14,11,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76392 : Forces 17 181 15 [1,3,12,0,6,0,8,0,10,9,13,0,11,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step59118 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,13,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76388⟩, True.intro⟩, step76389⟩, True.intro⟩, step76390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76391⟩, True.intro⟩, step76392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59119 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,0,13,11,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step59120 : Forces 17 181 14 [1,3,12,0,6,0,8,0,10,9,0,0,11,13,5,2] [] Required := by
  refine priced 10000 [(714,p 0x10ba6ad431692e520e4c831478c41852082902),(715,p 0x36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step36039 : Forces 17 181 13 [1,3,12,0,6,0,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step59114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59115⟩, True.intro⟩, step59116⟩, True.intro⟩, step59117⟩, True.intro⟩, True.intro⟩, step59118⟩, step59119⟩, True.intro⟩, step59120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36040 : Forces 17 181 13 [1,3,0,12,6,0,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(70,p 0x8507350ba6ad431692e5a0e54931441883c718838c2),(699,p 0x8507350ba6ad431692e520e4c8314398834518828c2),(70,p 0x8507350b66ad431692e520e4c8314398834518828c2),(210,p 0x42839a6d9316a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step36041 : Forces 17 181 13 [1,3,0,0,6,12,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(172,p 0x8507350c282d43969325a0e2d061482913c718838c2),(115,p 0x8507350ba6ad435692e5a0e29061482913c718838c2),(403,p 0x8507350ba6ad431692e520e250612828f34518828c2),(230,p 0x2141cd36c96b50b5a4990838b1c318818c2),(229,p 0x20e7192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step36042 : Forces 17 181 13 [1,3,0,0,6,0,8,12,10,9,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(74,p 0x8507350c26ad4316918b40b59ca94628f34618830c2),(124,p 0x8507350c26ad4316918b40b59ca92628f34618830c2),(74,p 0x8507350ba6ad4316916b40b59ca92628f34518828c2),(24,p 0x8507350ba6ad4316916b40b59c992628f34518828c2),(74,p 0x42839a85d356a18b48b5a0992628f34518828c2),(173,p 0x42839a85d356a18b48b5a0990628f34518828c2),(74,p 0x42839a85d356a18b48b5a0990628f2c518828c2),(25,p 0x42839a85d356a18b48b5a0990628b2c518828c2),(74,p 0x42839a85b316a18b48b5a0990628b2c518828c2),(420,p 0x2141cd36c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step59121 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76393 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,12,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76394 : Forces 17 181 15 [1,3,13,14,6,0,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step76395 : Forces 17 181 15 [1,3,13,0,6,14,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine priced 9998 [(294,p 0x2141cd428316398a1ac4992d0716830a41489041872083902),(294,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(588,p 0x20e70c6304210),(295,p 0x1ee70c6304210)] ?_
  decide +kernel

theorem step76396 : Forces 17 181 15 [1,3,13,0,6,0,8,14,10,9,12,0,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76397 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,12,14,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76398 : Forces 17 181 15 [1,3,13,0,6,0,8,0,10,9,12,0,11,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step59122 : Forces 17 181 14 [1,3,13,0,6,0,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76394⟩, True.intro⟩, step76395⟩, True.intro⟩, step76396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76397⟩, True.intro⟩, step76398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59123 : Forces 17 181 14 [1,3,0,13,6,0,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59124 : Forces 17 181 14 [1,3,0,0,6,13,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59125 : Forces 17 181 14 [1,3,0,0,6,0,8,13,10,9,12,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59126 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,13,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59127 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,0,11,13,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step36043 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step59121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59122⟩, step59123⟩, True.intro⟩, step59124⟩, True.intro⟩, step59125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59126⟩, True.intro⟩, step59127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36044 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,12,11,0,5,2] [] Required := by
  refine priced 10002 [(20,p 0x850734839884f5a86ad264b41ca94628f34618830c2),(7,p 0x850734839884f5a86ad264b41ca92628f34618830c2),(116,p 0x850734839884d5a862d264b41ca92628f34618830c2),(27,p 0x850734839884d5a862d264b41ca92628f34518828c2),(20,p 0x850734839874d5a862d25ca41ca92628f34518828c2),(652,p 0x850734839874d5a862d25ca41c990628f34518828c2),(27,p 0x850734839874d5a862d25ca41c990628f2c518828c2),(20,p 0x85073483986cd5a862d25ca41c990628d2c518828c2),(123,p 0x850734c96b51321071e398a1c318818c2)] ?_
  decide +kernel

theorem step36045 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,0,11,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17876 : Forces 17 181 12 [1,3,0,0,6,0,8,0,10,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36039⟩, step36040⟩, True.intro⟩, step36041⟩, True.intro⟩, step36042⟩, True.intro⟩, True.intro⟩, step36043⟩, step36044⟩, True.intro⟩, step36045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36046 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step36047 : Forces 17 181 13 [1,3,12,0,6,0,8,0,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step36048 : Forces 17 181 13 [1,3,0,12,6,0,8,0,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 13 16 18 ?_
  decide +kernel

theorem step36049 : Forces 17 181 13 [1,3,0,0,6,12,8,0,10,9,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step36050 : Forces 17 181 13 [1,3,0,0,6,0,8,12,10,9,0,0,0,11,5,2] [] Required := by
  refine priced 10002 [(51,p 0x430be6ad4316918b40b59ca94628f2c518828c2),(17,p 0x430be6ad4316918b40b59ca92628f2c518828c2),(51,p 0x430b662d4316916b40b59ca92628f2c518828c2),(791,p 0x430b662d4316916b40b59c990628f2c518828c2),(17,p 0x430b662d4316916b40b59c990628d2c518828c2),(51,p 0x2185b316a18b48b5a0990628d2c518828c2),(119,p 0x10bac98b50b5a488e628b1c318818c2),(51,p 0x6d964b5a878c62891c318818c2),(230,p 0x1b64b5ac318c1c318818c2)] ?_
  decide +kernel

theorem step59128 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59129 : Forces 17 181 14 [1,3,13,0,6,0,8,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step59130 : Forces 17 181 14 [1,3,0,13,6,0,8,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59131 : Forces 17 181 14 [1,3,0,0,6,13,8,0,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59132 : Forces 17 181 14 [1,3,0,0,6,0,8,13,10,9,12,0,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59133 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,13,0,11,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59134 : Forces 17 181 14 [1,3,0,0,6,0,8,0,10,9,12,0,13,11,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step36051 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,12,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step59128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59129⟩, step59130⟩, True.intro⟩, step59131⟩, True.intro⟩, step59132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59133⟩, step59134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36052 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,12,0,11,5,2] [] Required := by
  refine priced 99 [(3,p 0x4283588505a872d264c41ca9462913c718838c2),(3,p 0x4283586cc5a862d25ca41c990628f2c518828c2),(1,p 0x4283586cc5a862d25ca41c990628d2c518828c2),(1,p 0x4283586cc5a862d254a41c890628d2c518828c2)] ?_
  decide +kernel

theorem step36053 : Forces 17 181 13 [1,3,0,0,6,0,8,0,10,9,0,0,12,11,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2174d5a862d25ca41c992628f34518828c2),(465,p 0x2174d5a862d25ca41c990628f2c518828c2),(117,p 0x216cc5a862d25ca41c990628f2c518828c2),(116,p 0x216cc5a85ad254a41c88e628d2c518828c2),(465,p 0x1b64b5a85ad24c841c78e628b24318818c2),(233,p 0x195cb5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17877 : Forces 17 181 12 [1,3,0,0,6,0,8,0,10,9,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step36046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36047⟩, step36048⟩, True.intro⟩, step36049⟩, True.intro⟩, step36050⟩, True.intro⟩, True.intro⟩, step36051⟩, step36052⟩, step36053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7478 : Forces 17 181 11 [1,3,0,0,6,0,8,0,10,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step17869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17870⟩, step17871⟩, True.intro⟩, step17872⟩, True.intro⟩, step17873⟩, True.intro⟩, True.intro⟩, step17874⟩, step17875⟩, step17876⟩, step17877⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
