import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17815 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,10,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d264b41ca92628f34618830c2),(4,p 0x2186184d5a862d25cb41ca90628f34618830c2),(12,p 0x2186174d5a862d25ca41c990628f34518828c2),(8,p 0x2185b64c5a85ad254941c88e628b24418820c2),(4,p 0x10b6cb25ad444841c78c62891c318818c2),(2,p 0x42db25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step35902 : Forces 17 181 13 [1,3,11,0,6,0,8,0,9,10,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step35903 : Forces 17 181 13 [1,3,11,12,6,0,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step35904 : Forces 17 181 13 [1,3,11,0,6,12,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(217,p 0x861861356a1ab4992d0714830a41478e41872083902),(218,p 0x861861356a18b4992d0714830941478c41862083102),(217,p 0x86185d356a18b4972d0714830941478c41862083102),(435,p 0x42db2b96b5084202108),(435,p 0x10b6c96b5884202108)] ?_
  decide +kernel

theorem step35905 : Forces 17 181 13 [1,3,11,0,6,0,8,12,9,10,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x86185b356a18b48b5a05ace54931468a41852082902),(477,p 0x10b6c96b5863182108)] ?_
  decide +kernel

theorem step58947 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,12,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step58948 : Forces 17 181 14 [1,3,11,13,6,0,8,0,9,10,12,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58949 : Forces 17 181 14 [1,3,11,0,6,13,8,0,9,10,12,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58950 : Forces 17 181 14 [1,3,11,0,6,0,8,13,9,10,12,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step58951 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,12,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step120809 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,12,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120810 : Forces 17 181 17 [1,3,11,16,6,0,8,0,9,10,12,0,13,0,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step120811 : Forces 17 181 17 [1,3,11,0,6,16,8,0,9,10,12,0,13,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step120812 : Forces 17 181 17 [1,3,11,0,6,0,8,16,9,10,12,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x850734f9ac58c62863124c831468a41852082902),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step120813 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,12,16,13,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step150748 : Forces 17 181 18 [1,3,11,0,6,0,8,0,9,10,12,0,13,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step150749 : Forces 17 181 18 [1,3,11,17,6,0,8,0,9,10,12,0,13,16,5,2] [] Required := by
  refine collision 3 5 13 16 23 ?_
  decide +kernel

theorem step150750 : Forces 17 181 18 [1,3,11,0,6,17,8,0,9,10,12,0,13,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step150751 : Forces 17 181 18 [1,3,11,0,6,0,8,17,9,10,12,0,13,16,5,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step150752 : Forces 17 181 18 [1,3,11,0,6,0,8,0,9,10,12,17,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step120814 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,12,0,13,16,5,2] [] Required := by
  refine splitGap ?_ step150748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150749⟩, True.intro⟩, step150750⟩, True.intro⟩, step150751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95908 : Forces 17 181 16 [1,3,11,0,6,0,8,0,9,10,12,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step120809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120810⟩, True.intro⟩, step120811⟩, True.intro⟩, step120812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120813⟩, True.intro⟩, step120814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76308 : Forces 17 181 15 [1,3,11,0,6,0,8,0,9,10,12,0,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95908
  decide +kernel

theorem step58952 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,12,0,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76308
  decide +kernel

theorem step58953 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step35906 : Forces 17 181 13 [1,3,11,0,6,0,8,0,9,10,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58948⟩, True.intro⟩, step58949⟩, True.intro⟩, step58950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58951⟩, step58952⟩, step58953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35907 : Forces 17 181 13 [1,3,11,0,6,0,8,0,9,10,0,12,0,0,5,2] [] Required := by
  refine priced 9997 [(339,p 0x86141ac4272d43569325a0e54a31478e41872083902),(56,p 0x86141ac366ad431692e520e4c831468a41852082902),(452,p 0x86141ac3662d431692e520e44831468a41852082902),(283,p 0x2135ad16b588420318c),(169,p 0xe7385ad6)] ?_
  decide +kernel

theorem step58954 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,0,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step58955 : Forces 17 181 14 [1,3,11,13,6,0,8,0,9,10,0,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58956 : Forces 17 181 14 [1,3,11,0,6,13,8,0,9,10,0,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58957 : Forces 17 181 14 [1,3,11,0,6,0,8,13,9,10,0,0,12,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141cd42d9ab50c5a45ad04c831468c41852082902),(527,p 0x2141cd3ad98b50b5a45ad044831468a41852082902),(1579,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step120815 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,13,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120816 : Forces 17 181 17 [1,3,11,16,6,0,8,0,9,10,13,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step120817 : Forces 17 181 17 [1,3,11,0,6,16,8,0,9,10,13,0,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(1,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step120818 : Forces 17 181 17 [1,3,11,0,6,0,8,16,9,10,13,0,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x850734f9ac58c62863124c831468a41852082902),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step120819 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,13,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120820 : Forces 17 181 17 [1,3,11,0,6,0,8,0,9,10,13,0,12,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step95909 : Forces 17 181 16 [1,3,11,0,6,0,8,0,9,10,13,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step120815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120816⟩, True.intro⟩, step120817⟩, True.intro⟩, step120818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120819⟩, True.intro⟩, step120820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76309 : Forces 17 181 15 [1,3,11,0,6,0,8,0,9,10,13,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95909
  decide +kernel

theorem step58958 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,13,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76309
  decide +kernel

theorem step58959 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,0,13,12,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step58960 : Forces 17 181 14 [1,3,11,0,6,0,8,0,9,10,0,0,12,13,5,2] [] Required := by
  refine priced 9 [(1,p 0xfb662d42d692a520e44731458a41852082902),(1,p 0x195cb5a842103c63142108),(1,p 0xc96b588420318c)] ?_
  decide +kernel

theorem step35908 : Forces 17 181 13 [1,3,11,0,6,0,8,0,9,10,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step58954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58955⟩, True.intro⟩, step58956⟩, True.intro⟩, step58957⟩, True.intro⟩, True.intro⟩, step58958⟩, step58959⟩, True.intro⟩, step58960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35909 : Forces 17 181 13 [1,3,11,0,6,0,8,0,9,10,0,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17816 : Forces 17 181 12 [1,3,11,0,6,0,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35903⟩, True.intro⟩, step35904⟩, True.intro⟩, step35905⟩, True.intro⟩, True.intro⟩, step35906⟩, step35907⟩, step35908⟩, step35909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17817 : Forces 17 181 12 [1,3,0,11,6,0,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine priced 10006 [(52,p 0x10c30c26ad43169325a0e54931441883c718838c2),(27,p 0x10c30c26ad43169325a0e549314398834618830c2),(52,p 0x10c30ba6ad431692e5a0e549314398834618830c2),(681,p 0x10c30ba6ad431692e520e4c8314398834518828c2),(52,p 0x10c2db662d431692e520e4c8314398834518828c2),(105,p 0x10c2db262d431692e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step17818 : Forces 17 181 12 [1,3,0,0,6,11,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17819 : Forces 17 181 12 [1,3,0,0,6,0,8,11,9,10,0,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step35910 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step58961 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,11,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step58962 : Forces 17 181 14 [1,3,12,13,6,0,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58963 : Forces 17 181 14 [1,3,12,0,6,13,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58964 : Forces 17 181 14 [1,3,12,0,6,0,8,13,9,10,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step58965 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,11,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step76310 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76311 : Forces 17 181 15 [1,3,12,14,6,0,8,0,9,10,11,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step76312 : Forces 17 181 15 [1,3,12,0,6,14,8,0,9,10,11,0,13,0,5,2] [] Required := by
  refine priced 9998 [(294,p 0x2141cd428316398a1ac4992d0716830a41489041872083902),(294,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(588,p 0x20e70c6304210),(295,p 0x1ee70c6304210)] ?_
  decide +kernel

theorem step76313 : Forces 17 181 15 [1,3,12,0,6,0,8,14,9,10,11,0,13,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76314 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,14,13,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76315 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,0,13,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step58966 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,11,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step76310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76311⟩, True.intro⟩, step76312⟩, True.intro⟩, step76313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76314⟩, True.intro⟩, step76315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76316 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,0,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step76317 : Forces 17 181 15 [1,3,12,14,6,0,8,0,9,10,11,0,0,13,5,2] [] Required := by
  refine collision 3 5 13 16 20 ?_
  decide +kernel

theorem step76318 : Forces 17 181 15 [1,3,12,0,6,14,8,0,9,10,11,0,0,13,5,2] [] Required := by
  refine collision 4 6 13 16 20 ?_
  decide +kernel

theorem step76319 : Forces 17 181 15 [1,3,12,0,6,0,8,14,9,10,11,0,0,13,5,2] [] Required := by
  refine priced 10002 [(455,p 0x4309ec58d62863124c931478c41862083102),(454,p 0x42f9ac58c62863124c831468a41852082902),(455,p 0x6cc630318c),(454,p 0x366318)] ?_
  decide +kernel

theorem step76320 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,14,0,13,5,2] [] Required := by
  refine priced 9999 [(312,p 0x10a0d6106ac835439a932620e5ca31488e41872083902),(157,p 0x10a0d6106ac735435a9325a0e54931478c41862083102),(156,p 0x42735835ab2e520e44731468a41852082902),(156,p 0x426b5835ab2a520e3c731458a41852082902)] ?_
  decide +kernel

theorem step76321 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,11,0,14,13,5,2] [] Required := by
  refine priced 33 [(1,p 0x84d62c6b1431892e520e44731468a41852082902),(2,p 0x366316318a2a4a0e3c731458a41842082102),(4,p 0x6cc62c990838f1cc5162106),(3,p 0x18c608420318c)] ?_
  decide +kernel

theorem step58967 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step76316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76317⟩, True.intro⟩, step76318⟩, True.intro⟩, step76319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76320⟩, step76321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35911 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58962⟩, True.intro⟩, step58963⟩, True.intro⟩, step58964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58965⟩, step58966⟩, step58967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35912 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(40,p 0x86185062c6b14358932620e5ca31449883c718838c2),(41,p 0x86184e62c6b1431892e5a0e54931441883c718838c2),(729,p 0x86184e62c6b1431892e520e4c8314398834518828c2),(40,p 0x86174d62c631431892e520e4c8314398834518828c2),(122,p 0x8616cc62c631431892e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step35913 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine priced 10008 [(100,p 0x86185062c73143589325a0e2d061682933c718838c2),(199,p 0x86185062c6b143189325a0e290612828f34618830c2),(99,p 0x86185062c6b1431892e5a0e290612828f34618830c2),(299,p 0x86185062c6b1431892e5a0e290610828f34618830c2),(447,p 0x85b318c1084091c318818c2),(199,p 0x3a6b5a)] ?_
  decide +kernel

theorem step35914 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,10,11,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step35915 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,11,12,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x86141ac20d58f6a86b5264c41ca9462913c718838c2),(132,p 0x430a0d60e6ac6b5464b41c990628f34518828c2),(263,p 0x430a0d60e6ac6b545ca41c990628f34518828c2),(131,p 0x430a0d60e6ac6b545ca41c990628d2c518828c2),(922,p 0xe73818c6)] ?_
  decide +kernel

theorem step58968 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,11,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76322 : Forces 17 181 15 [1,3,13,0,6,0,8,0,9,10,11,0,12,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76323 : Forces 17 181 15 [1,3,13,14,6,0,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step76324 : Forces 17 181 15 [1,3,13,0,6,14,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine priced 9998 [(294,p 0x2141cd428316398a1ac4992d0716830a41489041872083902),(294,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(588,p 0x20e70c6304210),(295,p 0x1ee70c6304210)] ?_
  decide +kernel

theorem step76325 : Forces 17 181 15 [1,3,13,0,6,0,8,14,9,10,11,0,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76326 : Forces 17 181 15 [1,3,13,0,6,0,8,0,9,10,11,14,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76327 : Forces 17 181 15 [1,3,13,0,6,0,8,0,9,10,11,0,12,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step58969 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step76322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76323⟩, True.intro⟩, step76324⟩, True.intro⟩, step76325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76326⟩, True.intro⟩, step76327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58970 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58971 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58972 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,10,11,0,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step58973 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,11,13,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step58974 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,11,0,12,13,5,2] [] Required := by
  refine collision 8 11 12 15 30 ?_
  decide +kernel

theorem step35916 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step58968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58969⟩, step58970⟩, True.intro⟩, step58971⟩, True.intro⟩, step58972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58973⟩, True.intro⟩, step58974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35917 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,11,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17820 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35911⟩, step35912⟩, True.intro⟩, step35913⟩, True.intro⟩, step35914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35915⟩, step35916⟩, step35917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17821 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,10,0,11,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0x10c283588505a86ad264c41ca9462913c718838c2),(271,p 0x10c2835874d5a862d25ca41c990628f34518828c2),(270,p 0x10c283586cc5a862d25ca41c990628d2c518828c2),(811,p 0xe73818c6)] ?_
  decide +kernel

theorem step35918 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41ca92628f34618830c2),(4,p 0x10a0e6a184d5a862d25cb41ca90628f34618830c2),(12,p 0x10a0e6a174d5a862d25ca41c990628f34518828c2),(8,p 0x10a0e69b64c5a85ad254941c88e628b24418820c2),(4,p 0x10738cb25ad444841c78c62891c318818c2),(2,p 0x41ce325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step58975 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,0,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step58976 : Forces 17 181 14 [1,3,12,13,6,0,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58977 : Forces 17 181 14 [1,3,12,0,6,13,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58978 : Forces 17 181 14 [1,3,12,0,6,0,8,13,9,10,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(76,p 0x42839a85d356a18b48b5a05ace54931478c41852082902),(303,p 0x2141cd42e9ab50c5a45ad054931478c41852082902),(76,p 0x2141cd42e9ab50c5a45ad054931468a41852082902),(378,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(76,p 0x2141cd42d98b50c5a45ad04c831458a41852082902),(227,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step76328 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,13,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76329 : Forces 17 181 15 [1,3,12,14,6,0,8,0,9,10,13,0,11,0,5,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step76330 : Forces 17 181 15 [1,3,12,0,6,14,8,0,9,10,13,0,11,0,5,2] [] Required := by
  refine priced 9998 [(294,p 0x2141cd428316398a1ac4992d0716830a41489041872083902),(294,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(588,p 0x20e70c6304210),(295,p 0x1ee70c6304210)] ?_
  decide +kernel

theorem step76331 : Forces 17 181 15 [1,3,12,0,6,0,8,14,9,10,13,0,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step76332 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,13,14,11,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76333 : Forces 17 181 15 [1,3,12,0,6,0,8,0,9,10,13,0,11,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step58979 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,13,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76329⟩, True.intro⟩, step76330⟩, True.intro⟩, step76331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76332⟩, True.intro⟩, step76333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58980 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,0,13,11,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step58981 : Forces 17 181 14 [1,3,12,0,6,0,8,0,9,10,0,0,11,13,5,2] [] Required := by
  refine priced 10000 [(714,p 0x10ba6ad431692e520e4c831478c41852082902),(715,p 0x36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step35919 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step58975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58976⟩, True.intro⟩, step58977⟩, True.intro⟩, step58978⟩, True.intro⟩, True.intro⟩, step58979⟩, step58980⟩, True.intro⟩, step58981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35920 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(70,p 0x8507350ba6ad431692e5a0e54931441883c718838c2),(699,p 0x8507350ba6ad431692e520e4c8314398834518828c2),(70,p 0x8507350b66ad431692e520e4c8314398834518828c2),(210,p 0x42839a6d9316a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step35921 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(172,p 0x8507350c282d43969325a0e2d061482913c718838c2),(115,p 0x8507350ba6ad435692e5a0e29061482913c718838c2),(403,p 0x8507350ba6ad431692e520e250612828f34518828c2),(230,p 0x2141cd36c96b50b5a4990838b1c318818c2),(229,p 0x20e7192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step35922 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,10,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(74,p 0x8507350c26ad4316918b40b59ca94628f34618830c2),(124,p 0x8507350c26ad4316918b40b59ca92628f34618830c2),(74,p 0x8507350ba6ad4316916b40b59ca92628f34518828c2),(24,p 0x8507350ba6ad4316916b40b59c992628f34518828c2),(74,p 0x42839a85d356a18b48b5a0992628f34518828c2),(173,p 0x42839a85d356a18b48b5a0990628f34518828c2),(74,p 0x42839a85d356a18b48b5a0990628f2c518828c2),(25,p 0x42839a85d356a18b48b5a0990628b2c518828c2),(74,p 0x42839a85b316a18b48b5a0990628b2c518828c2),(420,p 0x2141cd36c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step35923 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,12,0,11,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x8507350a0c58d6286b125cb41ca92628f34618830c2),(371,p 0x85073509ac58d62863125ca41c990628f2c518828c2),(123,p 0x2141cd36631654941c78e628b2c418820c2),(124,p 0x2141cd3663164c941c78e628b24318818c2),(123,p 0x2141cd3663164c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step35924 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,12,11,0,5,2] [] Required := by
  refine priced 10002 [(20,p 0x850734839884f5a86ad264b41ca94628f34618830c2),(7,p 0x850734839884f5a86ad264b41ca92628f34618830c2),(116,p 0x850734839884d5a862d264b41ca92628f34618830c2),(27,p 0x850734839884d5a862d264b41ca92628f34518828c2),(20,p 0x850734839874d5a862d25ca41ca92628f34518828c2),(652,p 0x850734839874d5a862d25ca41c990628f34518828c2),(27,p 0x850734839874d5a862d25ca41c990628f2c518828c2),(20,p 0x85073483986cd5a862d25ca41c990628d2c518828c2),(123,p 0x850734c96b51321071e398a1c318818c2)] ?_
  decide +kernel

theorem step35925 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,0,11,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step17822 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,10,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step35918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35919⟩, step35920⟩, True.intro⟩, step35921⟩, True.intro⟩, step35922⟩, True.intro⟩, True.intro⟩, step35923⟩, step35924⟩, True.intro⟩, step35925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35926 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step35927 : Forces 17 181 13 [1,3,12,0,6,0,8,0,9,10,0,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step35928 : Forces 17 181 13 [1,3,0,12,6,0,8,0,9,10,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 13 16 18 ?_
  decide +kernel

theorem step35929 : Forces 17 181 13 [1,3,0,0,6,12,8,0,9,10,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step35930 : Forces 17 181 13 [1,3,0,0,6,0,8,12,9,10,0,0,0,11,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2185b316a18b48b5a0a94628f2c518828c2),(667,p 0x2185b316a18b48b5a0990628b2c518828c2)] ?_
  decide +kernel

theorem step58982 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,12,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step58983 : Forces 17 181 14 [1,3,13,0,6,0,8,0,9,10,12,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step58984 : Forces 17 181 14 [1,3,0,13,6,0,8,0,9,10,12,0,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step58985 : Forces 17 181 14 [1,3,0,0,6,13,8,0,9,10,12,0,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58986 : Forces 17 181 14 [1,3,0,0,6,0,8,13,9,10,12,0,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step58987 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,12,13,0,11,5,2] [] Required := by
  refine priced 9997 [(354,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(265,p 0x8506b06b565ca41c890628d2c518828c2),(177,p 0x84e6b06b5654a41c88e628d2c518828c2)] ?_
  decide +kernel

theorem step58988 : Forces 17 181 14 [1,3,0,0,6,0,8,0,9,10,12,0,13,11,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step35931 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,12,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step58982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58983⟩, step58984⟩, True.intro⟩, step58985⟩, True.intro⟩, step58986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58987⟩, step58988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35932 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,12,0,11,5,2] [] Required := by
  refine priced 99 [(3,p 0x4283588505a872d264c41ca9462913c718838c2),(3,p 0x4283586cc5a862d25ca41c990628f2c518828c2),(1,p 0x4283586cc5a862d25ca41c990628d2c518828c2),(1,p 0x4283586cc5a862d254a41c890628d2c518828c2)] ?_
  decide +kernel

theorem step35933 : Forces 17 181 13 [1,3,0,0,6,0,8,0,9,10,0,0,12,11,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2174d5a862d25ca41c992628f34518828c2),(465,p 0x2174d5a862d25ca41c990628f2c518828c2),(117,p 0x216cc5a862d25ca41c990628f2c518828c2),(116,p 0x216cc5a85ad254a41c88e628d2c518828c2),(465,p 0x1b64b5a85ad24c841c78e628b24318818c2),(233,p 0x195cb5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17823 : Forces 17 181 12 [1,3,0,0,6,0,8,0,9,10,0,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step35926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35927⟩, step35928⟩, True.intro⟩, step35929⟩, True.intro⟩, step35930⟩, True.intro⟩, True.intro⟩, step35931⟩, step35932⟩, step35933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7468 : Forces 17 181 11 [1,3,0,0,6,0,8,0,9,10,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step17815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17816⟩, step17817⟩, True.intro⟩, step17818⟩, True.intro⟩, step17819⟩, True.intro⟩, True.intro⟩, step17820⟩, step17821⟩, step17822⟩, step17823⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
