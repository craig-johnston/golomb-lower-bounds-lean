import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17887 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,0,10,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41ca92628f34618830c2),(4,p 0x2141cd4309ab5195cb41ca90628f34618830c2),(12,p 0x2141cd42e9ab5195ca41c990628f34518828c2),(8,p 0x2141cd36c98b51754941c88e628b24418820c2),(4,p 0x41ce32c96b51544841c78c62891c318818c2),(2,p 0x10738c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step36086 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,0,0,10,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step36087 : Forces 17 181 13 [1,3,11,12,6,0,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step36088 : Forces 17 181 13 [1,3,11,0,6,12,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0x8507350c272d46d72d0716830a41488e41872083902),(208,p 0x8507350ba6ad4657290712830841478c41852082902),(625,p 0x2139cd32b96b51544841c2108)] ?_
  decide +kernel

theorem step36089 : Forces 17 181 13 [1,3,11,0,6,0,8,12,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9998 [(137,p 0x8507350c282d46cc4a0624e5ca31488e41872083902),(23,p 0x8507350ba6ad464b4a05a4e54931478c41852082902),(732,p 0x8507350b66ad45cb4a0524e4c831468a41852082902),(92,p 0x850734eb662d45ca4a0524e44831468a41852082902),(481,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step59191 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step59192 : Forces 17 181 14 [1,3,11,13,6,0,8,0,12,9,0,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step59193 : Forces 17 181 14 [1,3,11,0,6,13,8,0,12,9,0,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step59194 : Forces 17 181 14 [1,3,11,0,6,0,8,13,12,9,0,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step120899 : Forces 17 181 17 [1,3,11,0,6,0,8,0,12,9,13,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120900 : Forces 17 181 17 [1,3,11,16,6,0,8,0,12,9,13,0,10,0,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step120901 : Forces 17 181 17 [1,3,11,0,6,16,8,0,12,9,13,0,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step120902 : Forces 17 181 17 [1,3,11,0,6,0,8,16,12,9,13,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x85073509ac58d62863124c931478a41852082902)] ?_
  decide +kernel

theorem step120903 : Forces 17 181 17 [1,3,11,0,6,0,8,0,12,9,13,16,10,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120904 : Forces 17 181 17 [1,3,11,0,6,0,8,0,12,9,13,0,10,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step95958 : Forces 17 181 16 [1,3,11,0,6,0,8,0,12,9,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step120899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120900⟩, True.intro⟩, step120901⟩, True.intro⟩, step120902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120903⟩, True.intro⟩, step120904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76424 : Forces 17 181 15 [1,3,11,0,6,0,8,0,12,9,13,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95958
  decide +kernel

theorem step59195 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,13,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76424
  decide +kernel

theorem step59196 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,0,13,10,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step59197 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,0,0,10,13,5,2] [] Required := by
  refine priced 10000 [(714,p 0x10ba6ad431692e520e4c831478c41852082902),(715,p 0x36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step36090 : Forces 17 181 13 [1,3,11,0,6,0,8,0,12,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59192⟩, True.intro⟩, step59193⟩, True.intro⟩, step59194⟩, True.intro⟩, True.intro⟩, step59195⟩, step59196⟩, True.intro⟩, step59197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59198 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,12,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59199 : Forces 17 181 14 [1,3,11,13,6,0,8,0,0,9,12,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step59200 : Forces 17 181 14 [1,3,11,0,6,13,8,0,0,9,12,0,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59201 : Forces 17 181 14 [1,3,11,0,6,0,8,13,0,9,12,0,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step120905 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,12,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120906 : Forces 17 181 17 [1,3,11,16,6,0,8,0,13,9,12,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step120907 : Forces 17 181 17 [1,3,11,0,6,16,8,0,13,9,12,0,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step120908 : Forces 17 181 17 [1,3,11,0,6,0,8,16,13,9,12,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x85073509ac58d62863124c831478a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step120909 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,12,16,10,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step120910 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,12,0,10,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step95959 : Forces 17 181 16 [1,3,11,0,6,0,8,0,13,9,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step120905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120906⟩, True.intro⟩, step120907⟩, True.intro⟩, step120908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120909⟩, True.intro⟩, step120910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76425 : Forces 17 181 15 [1,3,11,0,6,0,8,0,13,9,12,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95959
  decide +kernel

theorem step59202 : Forces 17 181 14 [1,3,11,0,6,0,8,0,13,9,12,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76425
  decide +kernel

theorem step59203 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,12,13,10,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59204 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,12,0,10,13,5,2] [] Required := by
  refine priced 10004 [(127,p 0x10a0c590628db25a0e5ca31488e41872083902),(632,p 0x109ac58d628bae520e44831468a41852082902),(211,p 0x6cc62cba6420e3c731458841842082102),(422,p 0x6cc62cba6420e3c73142908),(127,p 0xc630aa2420e3c73142908)] ?_
  decide +kernel

theorem step36091 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59199⟩, True.intro⟩, step59200⟩, True.intro⟩, step59201⟩, step59202⟩, True.intro⟩, True.intro⟩, step59203⟩, True.intro⟩, step59204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36092 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,0,12,10,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x850734839874d5a8cae520e4c831478c41852082902),(1,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step36093 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,0,0,10,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x216cc5a8baa520e44831468a41852082902),(1,p 0x1964b5a8aa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step17888 : Forces 17 181 12 [1,3,11,0,6,0,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step36086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36087⟩, True.intro⟩, step36088⟩, True.intro⟩, step36089⟩, step36090⟩, True.intro⟩, step36091⟩, step36092⟩, True.intro⟩, step36093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17889 : Forces 17 181 12 [1,3,0,11,6,0,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10003 [(34,p 0x10a0e6a174d5a8cae5a0e54931441883c718838c2),(17,p 0x10a0e6a174d5a8cae5a0e549314418834518828c2),(33,p 0x10a0e6a174d5a8cae520e4c8314418834518828c2),(724,p 0x10a0e6a174d5a8cae520e4c8314398834518828c2),(51,p 0x10a0e69d6cc5a8bae520e4c8314398834518828c2),(33,p 0x10a0e69d6cc5a8baa520e448314398834518828c2),(152,p 0x850734db262d45d5250722398a24418820c2)] ?_
  decide +kernel

theorem step17890 : Forces 17 181 12 [1,3,0,0,6,11,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x10a0e6a18505a8db25a0e29061482913c718838c2),(67,p 0x10a0e6a18505a8db25a0e290614828f3c718838c2),(252,p 0x10a0e6a184d5a8cae5a0e290614828f3c718838c2),(51,p 0x10a0e69b64b5a8aaa4a0e210610828b24318818c2),(219,p 0x850734dae5ad4553210710830b1c318818c2),(185,p 0x839c6d72d6a2a42101c318818c2)] ?_
  decide +kernel

theorem step17891 : Forces 17 181 12 [1,3,0,0,6,0,8,11,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(190,p 0x10a0e6a18505a8d98940b49cb94629144718838c2),(191,p 0x10a0e6a16cd5a8b96940a49c992628f2c518828c2),(476,p 0x10a0e6a16cd5a8b96940a49c890628d2c518828c2),(159,p 0x10a0e69b64b5a8b94940949c78e628b1c318818c2),(32,p 0x850734db25ad45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step36094 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,0,10,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41ca92628f34618830c2),(4,p 0x10a0e6a184d5a862d25cb41ca90628f34618830c2),(12,p 0x10a0e6a174d5a862d25ca41c990628f34518828c2),(8,p 0x10a0e69b64c5a85ad254941c88e628b24418820c2),(4,p 0x10738cb25ad444841c78c62891c318818c2),(2,p 0x41ce325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step59205 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step59206 : Forces 17 181 14 [1,3,12,13,6,0,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step59207 : Forces 17 181 14 [1,3,12,0,6,13,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x42839a8613d6a1ab4992d0716830a41488e41872083902),(251,p 0x42839a861396a1ab4972d0714830a41478e41872083902),(126,p 0x42839a85b356a18b495290712830941478a41852082902),(252,p 0x850734dae5ad44c841c2108),(188,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step59208 : Forces 17 181 14 [1,3,12,0,6,0,8,13,11,9,0,0,10,0,5,2] [] Required := by
  refine priced 9999 [(76,p 0x42839a85d356a18b48b5a05ace54931478c41852082902),(303,p 0x2141cd42e9ab50c5a45ad054931478c41852082902),(76,p 0x2141cd42e9ab50c5a45ad054931468a41852082902),(378,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(76,p 0x2141cd42d98b50c5a45ad04c831458a41852082902),(227,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step76426 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,13,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76427 : Forces 17 181 15 [1,3,12,14,6,0,8,0,11,9,13,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step76428 : Forces 17 181 15 [1,3,12,0,6,14,8,0,11,9,13,0,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step76429 : Forces 17 181 15 [1,3,12,0,6,0,8,14,11,9,13,0,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step76430 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,13,14,10,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76431 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,13,0,10,14,5,2] [] Required := by
  refine priced 10000 [(625,p 0x84d62c6b1431892e520e44831478a41852082902),(312,p 0x1b318b2a4a0e3c731458a41842082102),(938,p 0x1b318b26420e3c73142908)] ?_
  decide +kernel

theorem step59209 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step76426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76427⟩, True.intro⟩, step76428⟩, True.intro⟩, step76429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76430⟩, True.intro⟩, step76431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59210 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,0,13,10,0,5,2] [] Required := by
  refine priced 10004 [(237,p 0x42839a41cc4272d435692e5a0e54931478c41862083102),(118,p 0x42839a41cc3a6ad431692e520e54931478c41852082902),(414,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(119,p 0x42839a41cc3662d431692e520e4c831468a41852082902),(177,p 0x41ce16b588420318c)] ?_
  decide +kernel

theorem step59211 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,0,0,10,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step36095 : Forces 17 181 13 [1,3,12,0,6,0,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59206⟩, True.intro⟩, step59207⟩, True.intro⟩, step59208⟩, True.intro⟩, True.intro⟩, step59209⟩, step59210⟩, True.intro⟩, step59211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36096 : Forces 17 181 13 [1,3,0,12,6,0,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(70,p 0x8507350ba6ad431692e5a0e54931441883c718838c2),(699,p 0x8507350ba6ad431692e520e4c8314398834518828c2),(70,p 0x8507350b66ad431692e520e4c8314398834518828c2),(210,p 0x42839a6d9316a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step36097 : Forces 17 181 13 [1,3,0,0,6,12,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36098 : Forces 17 181 13 [1,3,0,0,6,0,8,12,11,9,0,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36099 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,12,0,10,0,5,2] [] Required := by
  refine priced 10000 [(116,p 0x8507350a0c58f6286b1264b41cb9462913c718838c2),(698,p 0x85073509ac58d62863125ca41c990628f2c518828c2),(349,p 0x2141cd3663164c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step36100 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,12,10,0,5,2] [] Required := by
  refine priced 10002 [(20,p 0x850734839884f5a86ad264b41ca94628f34618830c2),(7,p 0x850734839884f5a86ad264b41ca92628f34618830c2),(116,p 0x850734839884d5a862d264b41ca92628f34618830c2),(27,p 0x850734839884d5a862d264b41ca92628f34518828c2),(20,p 0x850734839874d5a862d25ca41ca92628f34518828c2),(652,p 0x850734839874d5a862d25ca41c990628f34518828c2),(27,p 0x850734839874d5a862d25ca41c990628f2c518828c2),(20,p 0x85073483986cd5a862d25ca41c990628d2c518828c2),(123,p 0x850734c96b51321071e398a1c318818c2)] ?_
  decide +kernel

theorem step36101 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,0,10,12,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2174d5a862d25ca41c992628f34518828c2),(465,p 0x2174d5a862d25ca41c990628f2c518828c2),(117,p 0x216cc5a862d25ca41c990628f2c518828c2),(116,p 0x216cc5a85ad254a41c88e628d2c518828c2),(465,p 0x1b64b5a85ad24c841c78e628b24318818c2),(233,p 0x195cb5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17892 : Forces 17 181 12 [1,3,0,0,6,0,8,0,11,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step36094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36095⟩, step36096⟩, True.intro⟩, step36097⟩, True.intro⟩, step36098⟩, True.intro⟩, True.intro⟩, step36099⟩, step36100⟩, True.intro⟩, step36101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36102 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,0,10,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41ca92628f34618830c2),(4,p 0x10a0e6a1418b1ac5195cb41ca90628f34618830c2),(12,p 0x10a0e6a1398b1ac5195ca41c990628f34518828c2),(8,p 0x10a0e69b318b18c51754941c88e628b24418820c2),(4,p 0x10738c98c59544841c78c62891c318818c2),(2,p 0x41ce18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step59212 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,11,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59213 : Forces 17 181 14 [1,3,12,13,6,0,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step59214 : Forces 17 181 14 [1,3,12,0,6,13,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830a41488e41872083902),(810,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step59215 : Forces 17 181 14 [1,3,12,0,6,0,8,13,0,9,11,0,10,0,5,2] [] Required := by
  refine priced 9995 [(211,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(634,p 0x42839a84d62c6b145cb4a0524e4c831468a41852082902),(70,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(71,p 0x109ce68c63052523c63142108)] ?_
  decide +kernel

theorem step76432 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,11,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76433 : Forces 17 181 15 [1,3,12,14,6,0,8,0,13,9,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76434 : Forces 17 181 15 [1,3,12,0,6,14,8,0,13,9,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76435 : Forces 17 181 15 [1,3,12,0,6,0,8,14,13,9,11,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step76436 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,11,14,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76437 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,11,0,10,14,5,2] [] Required := by
  refine priced 10000 [(625,p 0x84d62c6b1431892e520e44831478a41852082902),(312,p 0x1b318b2a4a0e3c731458a41842082102),(938,p 0x1b318b26420e3c73142908)] ?_
  decide +kernel

theorem step59216 : Forces 17 181 14 [1,3,12,0,6,0,8,0,13,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step76432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76433⟩, True.intro⟩, step76434⟩, True.intro⟩, step76435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76436⟩, True.intro⟩, step76437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59217 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,11,13,10,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59218 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,11,0,10,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step36103 : Forces 17 181 13 [1,3,12,0,6,0,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59213⟩, True.intro⟩, step59214⟩, True.intro⟩, step59215⟩, step59216⟩, True.intro⟩, True.intro⟩, step59217⟩, True.intro⟩, step59218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36104 : Forces 17 181 13 [1,3,0,12,6,0,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine priced 10001 [(4,p 0x8507350a0c58d628cae5a0e5ca31449883c718838c2),(26,p 0x85073509cc58d628cae520e4c8314398834618830c2),(827,p 0x85073509cc58d628cae520e4c8314398834518828c2),(26,p 0x850734d98c58c628bae520e4c8314398834518828c2),(96,p 0x850734d98c58c628bae520e4c831439882c518828c2),(26,p 0x42839a6cc62cbaa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step36105 : Forces 17 181 13 [1,3,0,0,6,12,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step36106 : Forces 17 181 13 [1,3,0,0,6,0,8,12,0,9,11,0,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59219 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76438 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,11,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76439 : Forces 17 181 15 [1,3,13,14,6,0,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step76440 : Forces 17 181 15 [1,3,13,0,6,14,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step76441 : Forces 17 181 15 [1,3,13,0,6,0,8,14,12,9,11,0,10,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76442 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,11,14,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76443 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,11,0,10,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step59220 : Forces 17 181 14 [1,3,13,0,6,0,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step76438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76439⟩, True.intro⟩, step76440⟩, True.intro⟩, step76441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76442⟩, True.intro⟩, step76443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59221 : Forces 17 181 14 [1,3,0,13,6,0,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x42839a84e62c6b1431892e5a0e54931441883c718838c2),(806,p 0x42839a84e62c6b1431892e520e4c8314398834518828c2),(81,p 0x10a0e69b318b2a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step59222 : Forces 17 181 14 [1,3,0,0,6,13,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step59223 : Forces 17 181 14 [1,3,0,0,6,0,8,13,12,9,11,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59224 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,13,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59225 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,0,10,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step36107 : Forces 17 181 13 [1,3,0,0,6,0,8,0,12,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59220⟩, step59221⟩, True.intro⟩, step59222⟩, True.intro⟩, step59223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59224⟩, True.intro⟩, step59225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36108 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,12,10,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x850734839841cb20e51b64b41ca9462913c718838c2),(205,p 0x42839a41cc20e5995cb41c992628f34618830c2),(48,p 0x42839a41cc1ee5995cb41c992628f34618830c2),(84,p 0x42839a41cc1ce5995cb41c992628f34518828c2),(312,p 0x2141cd20e6195ca41c890628d2c518828c2),(72,p 0x2141cd1ce6175ca41c890628d2c518828c2),(48,p 0x109ee6954c841c78e628b1c318818c2),(97,p 0x109ce6954c841c78e628b1c318818c2),(72,p 0x20e71521081a318a1c318818c2),(24,p 0x20e71321081a318a1c318818c2),(48,p 0x839c4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step36109 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,0,10,12,5,2] [] Required := by
  refine priced 10002 [(182,p 0x21418b20c51b64b41ca9462913c718838c2),(545,p 0x21398b1ac5195ca41c890628f2c518828c2),(728,p 0x18c6154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step17893 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step36102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36103⟩, step36104⟩, True.intro⟩, step36105⟩, True.intro⟩, step36106⟩, step36107⟩, True.intro⟩, True.intro⟩, step36108⟩, True.intro⟩, step36109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17894 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,11,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0e690730e9ab5195ca41c990628f34518828c2),(1,p 0x10a0e690730e9ab5195ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step17895 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,0,10,11,5,2] [] Required := by
  refine priced 10000 [(34,p 0x430a0b51b64b41ca92628f34518828c2),(719,p 0x42e9ab5195ca41c990628f34518828c2),(35,p 0x42e9ab5195ca41c990628f2c518828c2),(34,p 0x42d9ab5175ca41c890628d2c518828c2),(171,p 0x32c96b5154c841c78c628b1c318818c2),(274,p 0x32b96b5154c841c78c628b1c318818c2),(171,p 0x32b96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7481 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17888⟩, step17889⟩, True.intro⟩, step17890⟩, True.intro⟩, step17891⟩, step17892⟩, True.intro⟩, step17893⟩, step17894⟩, True.intro⟩, step17895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17896 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41ca92628f34618830c2),(4,p 0x10c309ab5195cb41ca90628f34618830c2),(12,p 0x10c2e9ab5195ca41c990628f34518828c2),(8,p 0x10b6c98b51754941c88e628b24418820c2),(4,p 0xdb2c96b51544841c78c62891c318818c2),(2,p 0x36c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step17897 : Forces 17 181 12 [1,3,11,0,6,0,8,0,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step17898 : Forces 17 181 12 [1,3,0,11,6,0,8,0,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 13 16 17 ?_
  decide +kernel

theorem step17899 : Forces 17 181 12 [1,3,0,0,6,11,8,0,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 13 16 17 ?_
  decide +kernel

theorem step36110 : Forces 17 181 13 [1,3,0,0,6,0,8,11,0,9,0,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step36111 : Forces 17 181 13 [1,3,12,0,6,0,8,11,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step36112 : Forces 17 181 13 [1,3,0,12,6,0,8,11,0,9,0,0,0,10,5,2] [] Required := by
  refine priced 10006 [(15,p 0x430c282d46cc4a0624e5cb314518844818840c2),(21,p 0x430ba6ad464b4a0524e4c9314418834618830c2),(782,p 0x430ba6ad464b4a0524e4c8314398834518828c2),(21,p 0x42db262d464b4a0524e4c8314398834518828c2),(139,p 0x42db262d464b4a0524e44831439882c518828c2),(22,p 0x42db262d45cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step36113 : Forces 17 181 13 [1,3,0,0,6,12,8,11,0,9,0,0,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430c282d464c4a05a4e2d261492913c718838c2),(208,p 0x2185b316a2e5a50292712930f2c518828c2),(208,p 0x85b64b5a8a92940b1c318818c2),(417,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step36114 : Forces 17 181 13 [1,3,0,0,6,0,8,11,12,9,0,0,0,10,5,2] [] Required := by
  refine priced 10002 [(51,p 0x430be6ad4316918b40b59ca94628f2c518828c2),(17,p 0x430be6ad4316918b40b59ca92628f2c518828c2),(51,p 0x430b662d4316916b40b59ca92628f2c518828c2),(791,p 0x430b662d4316916b40b59c990628f2c518828c2),(17,p 0x430b662d4316916b40b59c990628d2c518828c2),(51,p 0x2185b316a18b48b5a0990628d2c518828c2),(119,p 0x10bac98b50b5a488e628b1c318818c2),(51,p 0x6d964b5a878c62891c318818c2),(230,p 0x1b64b5ac318c1c318818c2)] ?_
  decide +kernel

theorem step59226 : Forces 17 181 14 [1,3,0,0,6,0,8,11,0,9,12,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step59227 : Forces 17 181 14 [1,3,13,0,6,0,8,11,0,9,12,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59228 : Forces 17 181 14 [1,3,0,13,6,0,8,11,0,9,12,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step59229 : Forces 17 181 14 [1,3,0,0,6,13,8,11,0,9,12,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59230 : Forces 17 181 14 [1,3,0,0,6,0,8,11,13,9,12,0,0,10,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step59231 : Forces 17 181 14 [1,3,0,0,6,0,8,11,0,9,12,13,0,10,5,2] [] Required := by
  refine priced 9999 [(230,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(153,p 0x2141ac1cd58d6a8c96940b49c990628f34518828c2),(77,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(153,p 0x2141ac1cd58d6a8c96940a49c990628f2c518828c2),(153,p 0x10a0d60d6acc96940a49c890628f2c518828c2),(498,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step59232 : Forces 17 181 14 [1,3,0,0,6,0,8,11,0,9,12,0,13,10,5,2] [] Required := by
  refine priced 10000 [(94,p 0x10a0c590628d98940c49cb9462913c718838c2),(31,p 0x10a0c58e628c96940b49ca9462913c618830c2),(220,p 0x109cc58d628b96940b49c990628f2c518828c2),(313,p 0x109cc58d628b96940a49c890628d2c518828c2),(220,p 0x109ac58d628b96940a49c890628d2c518828c2),(470,p 0x63185494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step36115 : Forces 17 181 13 [1,3,0,0,6,0,8,11,0,9,12,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59227⟩, step59228⟩, True.intro⟩, step59229⟩, True.intro⟩, True.intro⟩, step59230⟩, True.intro⟩, True.intro⟩, step59231⟩, step59232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36116 : Forces 17 181 13 [1,3,0,0,6,0,8,11,0,9,0,12,0,10,5,2] [] Required := by
  refine priced 10002 [(323,p 0x4283588505a8d98940c49ca9462913c718838c2),(143,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(179,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(179,p 0x4283586cc5a8b94940a49c890628d2c518828c2),(215,p 0x16b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step36117 : Forces 17 181 13 [1,3,0,0,6,0,8,11,0,9,0,0,12,10,5,2] [] Required := by
  refine priced 9999 [(57,p 0x2184e5a8c96940b49ca92628f34518828c2),(170,p 0x2174d5a8c96940a49c992628f34518828c2),(57,p 0x2174d5a8c96940a49c990628f34518828c2),(57,p 0x2174d5a8c96940a49c990628f2c518828c2),(170,p 0x216cc5a8b96940a49c990628f2c518828c2),(398,p 0x216cc5a8b96940a49c890628d2c518828c2),(511,p 0xdb25ad45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step17900 : Forces 17 181 12 [1,3,0,0,6,0,8,11,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step36110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36111⟩, step36112⟩, True.intro⟩, step36113⟩, True.intro⟩, True.intro⟩, step36114⟩, True.intro⟩, step36115⟩, step36116⟩, step36117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36118 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step36119 : Forces 17 181 13 [1,3,12,0,6,0,8,0,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step36120 : Forces 17 181 13 [1,3,0,12,6,0,8,0,11,9,0,0,0,10,5,2] [] Required := by
  refine priced 10000 [(24,p 0x430be6ad4316932620e54a31449883c718838c2),(47,p 0x430ba6ad431692e5a0e54a31449883c718838c2),(739,p 0x430ba6ad431692e520e4c8314398834518828c2),(47,p 0x430b662d431692e520e4c8314398834518828c2),(119,p 0x42db262d431692e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step36121 : Forces 17 181 13 [1,3,0,0,6,12,8,0,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36122 : Forces 17 181 13 [1,3,0,0,6,0,8,12,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step59233 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,12,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59234 : Forces 17 181 14 [1,3,13,0,6,0,8,0,11,9,12,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59235 : Forces 17 181 14 [1,3,0,13,6,0,8,0,11,9,12,0,0,10,5,2] [] Required := by
  refine priced 9996 [(75,p 0x2185062c7314358932620e54a31449883c718838c2),(57,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(660,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(57,p 0x2174d62c631431892e520e44831439882c518828c2),(57,p 0x216cc62c631431892e520e44731439882c518828c2),(19,p 0x859318b2a4a0e44731439882c518828c2),(56,p 0x859318b2a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step59236 : Forces 17 181 14 [1,3,0,0,6,13,8,0,11,9,12,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59237 : Forces 17 181 14 [1,3,0,0,6,0,8,13,11,9,12,0,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59238 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,12,13,0,10,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59239 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,12,0,13,10,5,2] [] Required := by
  refine priced 10004 [(63,p 0x109cc58d62863125cb41c990628f34518828c2),(562,p 0x109cc58d62863125ca41c990628f34518828c2),(63,p 0x109cc58d62863125ca41c990628f2c518828c2),(125,p 0x84d62c63145ca41c88e628d2c518828c2),(374,p 0x3663164c841c78e628b1c318818c2),(313,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step36123 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,12,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59234⟩, step59235⟩, True.intro⟩, step59236⟩, True.intro⟩, step59237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59238⟩, step59239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36124 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,12,0,10,5,2] [] Required := by
  refine priced 10000 [(314,p 0x4283588505a86ad264c41ca9462913c718838c2),(126,p 0x4283586cc5a862d25ca41c990628f2c518828c2),(126,p 0x4283586cc5a862d25ca41c890628d2c518828c2),(252,p 0x4283586cc5a862d254a41c890628d2c518828c2),(125,p 0x35ad16b588420318c1c318818c2),(126,p 0x16b588420318c1c318818c2)] ?_
  decide +kernel

theorem step36125 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,0,0,12,10,5,2] [] Required := by
  refine priced 10002 [(116,p 0x2174d5a862d25ca41c992628f34518828c2),(465,p 0x2174d5a862d25ca41c990628f2c518828c2),(117,p 0x216cc5a862d25ca41c990628f2c518828c2),(116,p 0x216cc5a85ad254a41c88e628d2c518828c2),(465,p 0x1b64b5a85ad24c841c78e628b24318818c2),(233,p 0x195cb5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step17901 : Forces 17 181 12 [1,3,0,0,6,0,8,0,11,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step36118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36119⟩, step36120⟩, True.intro⟩, step36121⟩, True.intro⟩, step36122⟩, True.intro⟩, True.intro⟩, step36123⟩, step36124⟩, step36125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36126 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,0,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step36127 : Forces 17 181 13 [1,3,12,0,6,0,8,0,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step36128 : Forces 17 181 13 [1,3,0,12,6,0,8,0,0,9,11,0,0,10,5,2] [] Required := by
  refine priced 10004 [(49,p 0x430a0c58d628cb25a0e54931441883c718838c2),(24,p 0x430a0c58d628cb25a0e549314398834618830c2),(49,p 0x4309cc58d628cb25a0e549314398834618830c2),(707,p 0x4309cc58d628cae520e4c8314398834518828c2),(147,p 0x42d98c58c628bae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step36129 : Forces 17 181 13 [1,3,0,0,6,12,8,0,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step36130 : Forces 17 181 13 [1,3,0,0,6,0,8,12,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59240 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,0,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59241 : Forces 17 181 14 [1,3,13,0,6,0,8,0,12,9,11,0,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step59242 : Forces 17 181 14 [1,3,0,13,6,0,8,0,12,9,11,0,0,10,5,2] [] Required := by
  refine priced 9996 [(75,p 0x2185062c7314358932620e54a31449883c718838c2),(57,p 0x2184e62c6b1431892e5a0e4c8314398834518828c2),(660,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(57,p 0x2174d62c631431892e520e44831439882c518828c2),(57,p 0x216cc62c631431892e520e44731439882c518828c2),(19,p 0x859318b2a4a0e44731439882c518828c2),(56,p 0x859318b2a4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step59243 : Forces 17 181 14 [1,3,0,0,6,13,8,0,12,9,11,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step59244 : Forces 17 181 14 [1,3,0,0,6,0,8,13,12,9,11,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59245 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,13,0,10,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59246 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,11,0,13,10,5,2] [] Required := by
  refine priced 10004 [(63,p 0x109cc58d62863125cb41c990628f34518828c2),(562,p 0x109cc58d62863125ca41c990628f34518828c2),(63,p 0x109cc58d62863125ca41c990628f2c518828c2),(125,p 0x84d62c63145ca41c88e628d2c518828c2),(374,p 0x3663164c841c78e628b1c318818c2),(313,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step36131 : Forces 17 181 13 [1,3,0,0,6,0,8,0,12,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59241⟩, step59242⟩, True.intro⟩, step59243⟩, True.intro⟩, step59244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59245⟩, step59246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36132 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(444,p 0x42835841ab20d51b64c41ca9462913c718838c2),(223,p 0x42835839ab1ad5195ca41c890628d2c518828c2),(444,p 0x99084091c318818c2)] ?_
  decide +kernel

theorem step36133 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,11,0,12,10,5,2] [] Required := by
  refine priced 10002 [(182,p 0x21418b20c51b64b41ca9462913c718838c2),(545,p 0x21398b1ac5195ca41c890628f2c518828c2),(728,p 0x18c6154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step17902 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step36126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36127⟩, step36128⟩, True.intro⟩, step36129⟩, True.intro⟩, step36130⟩, step36131⟩, True.intro⟩, True.intro⟩, step36132⟩, step36133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17903 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 999999 [(26063,p 0x8506b10a0b51b64c41ca9462913c718838c2),(5487,p 0x8506b0d98b5195ca41c992628f2c518828c2),(19204,p 0x8506b0d98b5195ca41c890628d2c518828c2),(34294,p 0x8506b0d98b51954a41c890628d2c518828c2),(20576,p 0xd6b4c96b51544841c78c62891c318818c2),(2744,p 0xd6b45ad655121071e318a1c318818c2),(2743,p 0x35ad16b59321081a318a1c318818c2)] ?_
  decide +kernel

theorem step17904 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 10000 [(34,p 0x430a0b51b64b41ca92628f34518828c2),(719,p 0x42e9ab5195ca41c990628f34518828c2),(35,p 0x42e9ab5195ca41c990628f2c518828c2),(34,p 0x42d9ab5175ca41c890628d2c518828c2),(171,p 0x32c96b5154c841c78c628b1c318818c2),(274,p 0x32b96b5154c841c78c628b1c318818c2),(171,p 0x32b96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7482 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step17896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17897⟩, step17898⟩, True.intro⟩, step17899⟩, True.intro⟩, step17900⟩, step17901⟩, True.intro⟩, step17902⟩, step17903⟩, step17904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7483 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c283166d964b41ca92628f34618830c2),(4,p 0x430c283166d95cb41ca90628f34618830c2),(12,p 0x430c273166d95ca41c990628f34518828c2),(8,p 0x430b6631665754941c88e628b24418820c2),(4,p 0x42db263165d544841c78c62891c318818c2),(2,p 0x10b6631855321080c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
