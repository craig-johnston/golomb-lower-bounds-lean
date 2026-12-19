import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17860 : Forces 17 181 12 [1,3,10,0,6,0,8,0,0,9,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e54931478c41862083102),(4,p 0x2186184d5a8cae5a0e54831478c41862083102),(12,p 0x2186174d5a8cae520e4c831478c41852082902),(8,p 0x2185b64c5a8baa4a0e44731458841842082102),(4,p 0x216d964b5a8aa2420e3c63142108),(2,p 0x85b64b5ac99084063182108)] ?_
  decide +kernel

theorem step17861 : Forces 17 181 12 [1,3,10,11,6,0,8,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad46592d072a498a1cc40c61863083182),(4,p 0x10c30c26ad46572d072a418a1cc40c61863083182),(12,p 0x430c2e9ab5195ca41c99062873103186),(8,p 0x10c2db262d45d5250722398a),(4,p 0x10b6cb25ad455121071e318a),(2,p 0x42db25ad64c8420318c)] ?_
  decide +kernel

theorem step17862 : Forces 17 181 12 [1,3,10,0,6,11,8,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(326,p 0x10c30c282d46d92d0716830a41488e41872083902),(217,p 0x10c30ba6ad46572d0714830a41488e41872083902),(218,p 0x42db6b96b51544841c2108),(217,p 0x10b6cae5ad45484202108),(326,p 0x42db25ad64c84202108),(218,p 0x216d92d6b264210)] ?_
  decide +kernel

theorem step17863 : Forces 17 181 12 [1,3,10,0,6,0,8,11,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9996 [(88,p 0x10c30c282d46cc4a0624e5ca31489041872083902),(89,p 0x10c30c282d46cc4a0624e54a31489041872083902),(88,p 0x10c30c282d46cc4a0624e54a31488e41872083902),(89,p 0x10c30b66ad464b4a0524e44831468a41852082902),(265,p 0x10c2fb662d45cb4a0524e44831468a41852082902),(266,p 0x10c2eb662d45ca4a0524e44831458a41852082902),(619,p 0xfb6c96b5894a4318c)] ?_
  decide +kernel

theorem step35998 : Forces 17 181 13 [1,3,10,0,6,0,8,0,11,9,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step35999 : Forces 17 181 13 [1,3,10,12,6,0,8,0,11,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step36000 : Forces 17 181 13 [1,3,10,0,6,12,8,0,11,9,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36001 : Forces 17 181 13 [1,3,10,0,6,0,8,12,11,9,0,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step95913 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,12,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step95914 : Forces 17 181 16 [1,3,10,15,6,0,8,0,11,9,12,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step95915 : Forces 17 181 16 [1,3,10,0,6,15,8,0,11,9,12,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step95916 : Forces 17 181 16 [1,3,10,0,6,0,8,15,11,9,12,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c628631244831468a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step95917 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,12,15,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x430a0d6106ac835435a932620e54a31488e41872083902),(256,p 0x218506b06b5635aa2e520e44831468a41852082902),(128,p 0x10c2735835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120839 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,12,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120840 : Forces 17 181 17 [1,3,10,16,6,0,8,0,11,9,12,0,15,0,5,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step120841 : Forces 17 181 17 [1,3,10,0,6,16,8,0,11,9,12,0,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(1,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step120842 : Forces 17 181 17 [1,3,10,0,6,0,8,16,11,9,12,0,15,0,5,2] [] Required := by
  refine priced 10000 [(889,p 0x85073509ac58d62863124c931468a41852082902),(222,p 0x42839a6cd62c63144c831468a41852082902),(222,p 0xe738318c)] ?_
  decide +kernel

theorem step120843 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,12,16,15,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120844 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,12,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step95918 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,12,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step120839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120840⟩, True.intro⟩, step120841⟩, True.intro⟩, step120842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120843⟩, True.intro⟩, step120844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95919 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,12,0,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step76367 : Forces 17 181 15 [1,3,10,0,6,0,8,0,11,9,12,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step95913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95914⟩, True.intro⟩, step95915⟩, True.intro⟩, step95916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95917⟩, step95918⟩, step95919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59080 : Forces 17 181 14 [1,3,10,0,6,0,8,0,11,9,12,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76367
  decide +kernel

theorem step36002 : Forces 17 181 13 [1,3,10,0,6,0,8,0,11,9,12,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59080
  decide +kernel

theorem step36003 : Forces 17 181 13 [1,3,10,0,6,0,8,0,11,9,0,12,0,0,5,2] [] Required := by
  refine priced 9997 [(339,p 0x86141ac4272d43569325a0e54a31478e41872083902),(56,p 0x86141ac366ad431692e520e4c831468a41852082902),(452,p 0x86141ac3662d431692e520e44831468a41852082902),(283,p 0x2135ad16b588420318c),(169,p 0xe7385ad6)] ?_
  decide +kernel

theorem step95920 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,0,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step95921 : Forces 17 181 16 [1,3,10,15,6,0,8,0,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step95922 : Forces 17 181 16 [1,3,10,0,6,15,8,0,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x42839a861396a1ab4992d0714830a41478e41872083902),(212,p 0x42839a85f356a1ab4972d0714830a41478e41872083902),(53,p 0x42839a85b356a18b4972d0714830941478c41862083102),(794,p 0x839c64b5ac4210)] ?_
  decide +kernel

theorem step95923 : Forces 17 181 16 [1,3,10,0,6,0,8,15,11,9,0,0,12,0,5,2] [] Required := by
  refine priced 3335 [(44,p 0x42839a85b356a18b48b5a05ace54931478c41862083102),(263,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(44,p 0x2141cd3ad98b50b5a45ad04c831468a41852082902),(263,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step120845 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,15,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120846 : Forces 17 181 17 [1,3,10,16,6,0,8,0,11,9,15,0,12,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step120847 : Forces 17 181 17 [1,3,10,0,6,16,8,0,11,9,15,0,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step120848 : Forces 17 181 17 [1,3,10,0,6,0,8,16,11,9,15,0,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step120849 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,15,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120850 : Forces 17 181 17 [1,3,10,0,6,0,8,0,11,9,15,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step95924 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,15,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step120845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120846⟩, True.intro⟩, step120847⟩, True.intro⟩, step120848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120849⟩, True.intro⟩, step120850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95925 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,0,15,12,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42839a41cc4272d43569325a0e54a31478e41872083902),(820,p 0x42839a41cc366ad431692a520e4c831468a41852082902),(164,p 0x39ce16b588420318c),(327,p 0xe738318c)] ?_
  decide +kernel

theorem step95926 : Forces 17 181 16 [1,3,10,0,6,0,8,0,11,9,0,0,12,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step76368 : Forces 17 181 15 [1,3,10,0,6,0,8,0,11,9,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step95920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95921⟩, True.intro⟩, step95922⟩, True.intro⟩, step95923⟩, True.intro⟩, True.intro⟩, step95924⟩, step95925⟩, True.intro⟩, step95926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59081 : Forces 17 181 14 [1,3,10,0,6,0,8,0,11,9,0,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76368
  decide +kernel

theorem step36004 : Forces 17 181 13 [1,3,10,0,6,0,8,0,11,9,0,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59081
  decide +kernel

theorem step36005 : Forces 17 181 13 [1,3,10,0,6,0,8,0,11,9,0,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step17864 : Forces 17 181 12 [1,3,10,0,6,0,8,0,11,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35999⟩, True.intro⟩, step36000⟩, True.intro⟩, step36001⟩, True.intro⟩, True.intro⟩, step36002⟩, step36003⟩, step36004⟩, step36005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36006 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step36007 : Forces 17 181 13 [1,3,10,12,6,0,8,0,0,9,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step36008 : Forces 17 181 13 [1,3,10,0,6,12,8,0,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step36009 : Forces 17 181 13 [1,3,10,0,6,0,8,12,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step95927 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step95928 : Forces 17 181 16 [1,3,10,15,6,0,8,0,12,9,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step95929 : Forces 17 181 16 [1,3,10,0,6,15,8,0,12,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step95930 : Forces 17 181 16 [1,3,10,0,6,0,8,15,12,9,11,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c628631244831468a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step95931 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,11,15,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x430a0d6106ac835435a932620e54a31488e41872083902),(256,p 0x218506b06b5635aa2e520e44831468a41852082902),(128,p 0x10c2735835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120851 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120852 : Forces 17 181 17 [1,3,10,16,6,0,8,0,12,9,11,0,15,0,5,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step120853 : Forces 17 181 17 [1,3,10,0,6,16,8,0,12,9,11,0,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316358a1ac4992d0714830a41478e41872083902),(1,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step120854 : Forces 17 181 17 [1,3,10,0,6,0,8,16,12,9,11,0,15,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step120855 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,11,16,15,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120856 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,11,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step95932 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step120851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120852⟩, True.intro⟩, step120853⟩, True.intro⟩, step120854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120855⟩, True.intro⟩, step120856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95933 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,11,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step76369 : Forces 17 181 15 [1,3,10,0,6,0,8,0,12,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step95927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95928⟩, True.intro⟩, step95929⟩, True.intro⟩, step95930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95931⟩, step95932⟩, step95933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59082 : Forces 17 181 14 [1,3,10,0,6,0,8,0,12,9,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76369
  decide +kernel

theorem step36010 : Forces 17 181 13 [1,3,10,0,6,0,8,0,12,9,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59082
  decide +kernel

theorem step36011 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,11,12,0,0,5,2] [] Required := by
  refine priced 10001 [(367,p 0x86141ac20d5906a8db2620e54a31488e41872083902),(183,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(184,p 0x4309cd60d6accae520e44831468a41852082902),(459,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step95934 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,11,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step95935 : Forces 17 181 16 [1,3,10,15,6,0,8,0,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step95936 : Forces 17 181 16 [1,3,10,0,6,15,8,0,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 9997 [(392,p 0x42839a85062c83146d92d0714830a41488e41872083902),(196,p 0x42839a85062c73146d72d0714830a41488e41872083902),(785,p 0x39ce264210)] ?_
  decide +kernel

theorem step95937 : Forces 17 181 16 [1,3,10,0,6,0,8,15,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x42839a85062c83146cc4a05a4e54a31488e41872083902),(384,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(769,p 0xe7384a52)] ?_
  decide +kernel

theorem step120857 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120858 : Forces 17 181 17 [1,3,10,16,6,0,8,0,15,9,11,0,12,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step120859 : Forces 17 181 17 [1,3,10,0,6,16,8,0,15,9,11,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step120860 : Forces 17 181 17 [1,3,10,0,6,0,8,16,15,9,11,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step120861 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,11,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120862 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,11,0,12,16,5,2] [] Required := by
  refine collision 8 11 12 16 35 ?_
  decide +kernel

theorem step95938 : Forces 17 181 16 [1,3,10,0,6,0,8,0,15,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step120857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120858⟩, True.intro⟩, step120859⟩, True.intro⟩, step120860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120861⟩, True.intro⟩, step120862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95939 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,11,15,12,0,5,2] [] Required := by
  refine priced 200 [(3,p 0x42839a41cc20e590728db2620e5ca31488e41872083902),(4,p 0x42839a41cc20e590728db25a0e54931488e41872083902),(9,p 0x2141cd20e60e72ccae520e44831468a41852082902),(5,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step95940 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,11,0,12,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step76370 : Forces 17 181 15 [1,3,10,0,6,0,8,0,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step95934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95935⟩, True.intro⟩, step95936⟩, True.intro⟩, step95937⟩, step95938⟩, True.intro⟩, True.intro⟩, step95939⟩, True.intro⟩, step95940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59083 : Forces 17 181 14 [1,3,10,0,6,0,8,0,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76370
  decide +kernel

theorem step36012 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59083
  decide +kernel

theorem step36013 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,11,0,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x42d9ac58c628baa4a0e44731468a41852082902),(3,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step17865 : Forces 17 181 12 [1,3,10,0,6,0,8,0,0,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36007⟩, True.intro⟩, step36008⟩, True.intro⟩, step36009⟩, step36010⟩, True.intro⟩, True.intro⟩, step36011⟩, step36012⟩, step36013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17866 : Forces 17 181 12 [1,3,10,0,6,0,8,0,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 10005 [(298,p 0x10c283588505a8db2620e54a31488e41872083902),(85,p 0x10c2835874d5a8cae520e54931478c41862083102),(426,p 0x10c283586cc5a8caa520e44831468a41852082902),(170,p 0x84d6b45ad64c8420318c),(340,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step36014 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step36015 : Forces 17 181 13 [1,3,10,12,6,0,8,0,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step36016 : Forces 17 181 13 [1,3,10,0,6,12,8,0,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0x8507350c272d46d72d0716830a41488e41872083902),(208,p 0x8507350ba6ad4657290712830841478c41852082902),(625,p 0x2139cd32b96b51544841c2108)] ?_
  decide +kernel

theorem step36017 : Forces 17 181 13 [1,3,10,0,6,0,8,12,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 9998 [(137,p 0x8507350c282d46cc4a0624e5ca31488e41872083902),(23,p 0x8507350ba6ad464b4a05a4e54931478c41852082902),(732,p 0x8507350b66ad45cb4a0524e4c831468a41852082902),(92,p 0x850734eb662d45ca4a0524e44831468a41852082902),(481,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step95941 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,0,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step95942 : Forces 17 181 16 [1,3,10,15,6,0,8,0,12,9,0,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step95943 : Forces 17 181 16 [1,3,10,0,6,15,8,0,12,9,0,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step95944 : Forces 17 181 16 [1,3,10,0,6,0,8,15,12,9,0,0,11,0,5,2] [] Required := by
  refine priced 3335 [(44,p 0x42839a85b356a18b48b5a05ace54931478c41862083102),(263,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(44,p 0x2141cd3ad98b50b5a45ad04c831468a41852082902),(263,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step120863 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,15,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120864 : Forces 17 181 17 [1,3,10,16,6,0,8,0,12,9,15,0,11,0,5,2] [] Required := by
  refine collision 0 5 8 11 36 ?_
  decide +kernel

theorem step120865 : Forces 17 181 17 [1,3,10,0,6,16,8,0,12,9,15,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step120866 : Forces 17 181 17 [1,3,10,0,6,0,8,16,12,9,15,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step120867 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,15,16,11,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120868 : Forces 17 181 17 [1,3,10,0,6,0,8,0,12,9,15,0,11,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step95945 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,15,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step120863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120864⟩, True.intro⟩, step120865⟩, True.intro⟩, step120866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120867⟩, True.intro⟩, step120868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95946 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,0,15,11,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42839a41cc4272d43569325a0e54a31478e41872083902),(820,p 0x42839a41cc366ad431692a520e4c831468a41852082902),(164,p 0x39ce16b588420318c),(327,p 0xe738318c)] ?_
  decide +kernel

theorem step95947 : Forces 17 181 16 [1,3,10,0,6,0,8,0,12,9,0,0,11,15,5,2] [] Required := by
  refine priced 10001 [(556,p 0x10b66ad431692e520e4c831468a41852082902),(555,p 0x10b662d42d692a520e44831468a41852082902),(1667,p 0xb5ac318c)] ?_
  decide +kernel

theorem step76371 : Forces 17 181 15 [1,3,10,0,6,0,8,0,12,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step95941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95942⟩, True.intro⟩, step95943⟩, True.intro⟩, step95944⟩, True.intro⟩, True.intro⟩, step95945⟩, step95946⟩, True.intro⟩, step95947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59084 : Forces 17 181 14 [1,3,10,0,6,0,8,0,12,9,0,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76371
  decide +kernel

theorem step36018 : Forces 17 181 13 [1,3,10,0,6,0,8,0,12,9,0,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59084
  decide +kernel

theorem step95948 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,12,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step95949 : Forces 17 181 16 [1,3,10,15,6,0,8,0,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step95950 : Forces 17 181 16 [1,3,10,0,6,15,8,0,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step95951 : Forces 17 181 16 [1,3,10,0,6,0,8,15,0,9,12,0,11,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x42839a85062c83146cc4a05a4e54a31488e41872083902),(384,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(769,p 0xe7384a52)] ?_
  decide +kernel

theorem step120869 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120870 : Forces 17 181 17 [1,3,10,16,6,0,8,0,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 0 5 8 11 36 ?_
  decide +kernel

theorem step120871 : Forces 17 181 17 [1,3,10,0,6,16,8,0,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step120872 : Forces 17 181 17 [1,3,10,0,6,0,8,16,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step120873 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,12,16,11,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120874 : Forces 17 181 17 [1,3,10,0,6,0,8,0,15,9,12,0,11,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step95952 : Forces 17 181 16 [1,3,10,0,6,0,8,0,15,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step120869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120870⟩, True.intro⟩, step120871⟩, True.intro⟩, step120872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120873⟩, True.intro⟩, step120874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95953 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,12,15,11,0,5,2] [] Required := by
  refine priced 200 [(3,p 0x42839a41cc20e590728db2620e5ca31488e41872083902),(4,p 0x42839a41cc20e590728db25a0e54931488e41872083902),(9,p 0x2141cd20e60e72ccae520e44831468a41852082902),(5,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step120875 : Forces 17 181 17 [1,3,10,0,6,0,8,0,0,9,12,0,11,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628cb25a0e54931478c41862083102),(4,p 0x10a0c58d628cae5a0e54831478c41862083102),(12,p 0x109cc58d628cae520e4c831478c41852082902),(8,p 0xd98c58c628baa4a0e44731458841842082102),(4,p 0x64c62caa2420e3c63142108),(2,p 0xc63099084063182108)] ?_
  decide +kernel

theorem step120876 : Forces 17 181 17 [1,3,10,16,6,0,8,0,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 3 5 13 16 22 ?_
  decide +kernel

theorem step120877 : Forces 17 181 17 [1,3,10,0,6,16,8,0,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step120878 : Forces 17 181 17 [1,3,10,0,6,0,8,16,0,9,12,0,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x84d62c6b145cb4a0524e44831468a41852082902),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step150765 : Forces 17 181 18 [1,3,10,0,6,0,8,0,16,9,12,0,11,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step150766 : Forces 17 181 18 [1,3,10,17,6,0,8,0,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 2 5 12 16 33 ?_
  decide +kernel

theorem step150767 : Forces 17 181 18 [1,3,10,0,6,17,8,0,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 4 7 12 15 31 ?_
  decide +kernel

theorem step150768 : Forces 17 181 18 [1,3,10,0,6,0,8,17,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 7 9 12 16 33 ?_
  decide +kernel

theorem step150769 : Forces 17 181 18 [1,3,10,0,6,0,8,0,16,9,12,17,11,15,5,2] [] Required := by
  refine priced 9997 [(339,p 0x325a0e54931478e41872083902),(508,p 0x2e520e44831468a41852082902),(678,p 0x8420318c)] ?_
  decide +kernel

theorem step120879 : Forces 17 181 17 [1,3,10,0,6,0,8,0,16,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step150765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150766⟩, True.intro⟩, step150767⟩, True.intro⟩, step150768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120880 : Forces 17 181 17 [1,3,10,0,6,0,8,0,0,9,12,16,11,15,5,2] [] Required := by
  refine priced 61 [(2,p 0xdb25a0e54a31488e41872083902),(3,p 0xcae520e44831468a41852082902),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step95954 : Forces 17 181 16 [1,3,10,0,6,0,8,0,0,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step120875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120876⟩, True.intro⟩, step120877⟩, True.intro⟩, step120878⟩, step120879⟩, True.intro⟩, True.intro⟩, step120880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76372 : Forces 17 181 15 [1,3,10,0,6,0,8,0,0,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step95948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95949⟩, True.intro⟩, step95950⟩, True.intro⟩, step95951⟩, step95952⟩, True.intro⟩, True.intro⟩, step95953⟩, True.intro⟩, step95954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59085 : Forces 17 181 14 [1,3,10,0,6,0,8,0,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76372
  decide +kernel

theorem step36019 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step59085
  decide +kernel

theorem step36020 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,0,12,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x850734839874d5a8cae520e4c831478c41852082902),(1,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step36021 : Forces 17 181 13 [1,3,10,0,6,0,8,0,0,9,0,0,11,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x216cc5a8baa520e44831468a41852082902),(1,p 0x1964b5a8aa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step17867 : Forces 17 181 12 [1,3,10,0,6,0,8,0,0,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36015⟩, True.intro⟩, step36016⟩, True.intro⟩, step36017⟩, step36018⟩, True.intro⟩, step36019⟩, step36020⟩, True.intro⟩, step36021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17868 : Forces 17 181 12 [1,3,10,0,6,0,8,0,0,9,0,0,0,11,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8616cd5a8cae520e4c831478c41862083102),(167,p 0x8616cd5a8cae520e4c831468c41852082902),(500,p 0x85d6cc5a8baa4a0e44731458a41852082902),(1500,p 0xdb25ad64c8420318c),(500,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step7474 : Forces 17 181 11 [1,3,10,0,6,0,8,0,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step17860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17861⟩, True.intro⟩, step17862⟩, True.intro⟩, step17863⟩, step17864⟩, True.intro⟩, step17865⟩, step17866⟩, step17867⟩, step17868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7475 : Forces 17 181 11 [1,3,0,10,6,0,8,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(21,p 0x2186184e5a8db2620e5ca314518844818840c2),(42,p 0x2186174d5a8cb25a0e54931441883c718838c2),(734,p 0x2186174d5a8cae520e4c8314398834518828c2),(42,p 0x218616cc5a8cae520e4c8314398834518828c2),(137,p 0x2185b64c5a8cae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step7476 : Forces 17 181 11 [1,3,0,0,6,10,8,0,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 137 [(6,p 0x2186184e5a8dae5a0e2d061482913c718838c2),(2,p 0x2186174d5a8cae520e250610828f34518828c2),(4,p 0x8616d72d6a2e990838b1c318818c2),(4,p 0x85b6572d6a2689083891c318818c2),(1,p 0x85b64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step7477 : Forces 17 181 11 [1,3,0,0,6,0,8,10,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x218618505a8d98940c49cb9462913c718838c2),(278,p 0x218616cc5a8b96940a49c990628d2c518828c2),(277,p 0x218616cc5a8b96940a49c890628d2c518828c2),(278,p 0x10b6cae5ad425290c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
