import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88682 : Forces 17 181 15 [1,3,0,0,12,10,0,8,0,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88683 : Forces 17 181 15 [1,3,14,0,12,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step88684 : Forces 17 181 15 [1,3,0,14,12,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430c272d464c4a0b94730939441c834618830c2),(278,p 0x430ba62d464b4a0a92730839439c834618830c2),(185,p 0x21759316a2e52504c839839ca24418820c2),(186,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step88685 : Forces 17 181 15 [1,3,0,0,12,10,14,8,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step88686 : Forces 17 181 15 [1,3,0,0,12,10,0,8,14,9,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step110095 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110096 : Forces 17 181 16 [1,3,15,0,12,10,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110097 : Forces 17 181 16 [1,3,0,15,12,10,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step110098 : Forces 17 181 16 [1,3,0,0,12,10,15,8,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step110099 : Forces 17 181 16 [1,3,0,0,12,10,0,8,15,9,14,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step110100 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step110101 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,14,0,15,6,5,2] [] Required := by
  refine priced 10003 [(494,p 0x10a0c58e628c98941728e612729134618830c2),(247,p 0x109ac58c628b96941520e610728d2c518828c2),(247,p 0x63185494a088e730b1c318818c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step88687 : Forces 17 181 15 [1,3,0,0,12,10,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110096⟩, step110097⟩, True.intro⟩, True.intro⟩, step110098⟩, True.intro⟩, step110099⟩, True.intro⟩, True.intro⟩, step110100⟩, step110101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110102 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step110103 : Forces 17 181 16 [1,3,15,0,12,10,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step110104 : Forces 17 181 16 [1,3,0,15,12,10,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(270,p 0x2141ac4272d464c4a0b94730939441c83c618830c2),(271,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(270,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step139043 : Forces 17 181 17 [1,3,0,0,12,10,15,8,0,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step139044 : Forces 17 181 17 [1,3,16,0,12,10,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step139045 : Forces 17 181 17 [1,3,0,16,12,10,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 42 [(2,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x4283586cc5a8b96940a49c4a4c34618828c2),(1,p 0x213dac3262d454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step139046 : Forces 17 181 17 [1,3,0,0,12,10,15,8,16,9,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step139047 : Forces 17 181 17 [1,3,0,0,12,10,15,8,0,9,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step139048 : Forces 17 181 17 [1,3,0,0,12,10,15,8,0,9,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step110105 : Forces 17 181 16 [1,3,0,0,12,10,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139044⟩, step139045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139046⟩, True.intro⟩, step139047⟩, True.intro⟩, step139048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139049 : Forces 17 181 17 [1,3,0,0,12,10,0,8,15,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step139050 : Forces 17 181 17 [1,3,16,0,12,10,0,8,15,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step139051 : Forces 17 181 17 [1,3,0,16,12,10,0,8,15,9,0,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d621356a18b48c5a0a94730939441c834618830c2)] ?_
  decide +kernel

theorem step139052 : Forces 17 181 17 [1,3,0,0,12,10,16,8,15,9,0,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step139053 : Forces 17 181 17 [1,3,0,0,12,10,0,8,15,9,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step139054 : Forces 17 181 17 [1,3,0,0,12,10,0,8,15,9,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step110106 : Forces 17 181 16 [1,3,0,0,12,10,0,8,15,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139050⟩, step139051⟩, True.intro⟩, True.intro⟩, step139052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139053⟩, True.intro⟩, step139054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139055 : Forces 17 181 17 [1,3,0,0,12,10,0,8,0,9,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(4,p 0x2141ac20d58d6a8c96941728e610728f34618830c2),(12,p 0x2141ac1cd58d6a8c96941524e610728f34518828c2),(8,p 0x84d6b0b94941320e60e728b24418820c2),(4,p 0x1ad68a4a488e73091c318818c2),(2,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step162780 : Forces 17 181 18 [1,3,16,0,12,10,0,8,0,9,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step162781 : Forces 17 181 18 [1,3,16,17,12,10,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step174108 : Forces 17 181 19 [1,3,16,0,12,10,17,8,0,9,15,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174109 : Forces 17 181 19 [1,3,16,18,12,10,17,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174110 : Forces 17 181 19 [1,3,16,0,12,10,17,8,18,9,15,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step174111 : Forces 17 181 19 [1,3,16,0,12,10,17,8,0,9,15,14,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step162782 : Forces 17 181 18 [1,3,16,0,12,10,17,8,0,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174112 : Forces 17 181 19 [1,3,16,0,12,10,0,8,17,9,15,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8b94730939478c41862083102),(4,p 0x2141ac20d58d6a8b94730839478c41862083102),(12,p 0x2141ac1cd58d6a8a92730839478c41852082902),(8,p 0x84d6b0990730739458841842082102),(4,p 0x6b5a4473982108),(2,p 0x1ad68739c2108)] ?_
  decide +kernel

theorem step174113 : Forces 17 181 19 [1,3,16,18,12,10,0,8,17,9,15,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174114 : Forces 17 181 19 [1,3,16,0,12,10,18,8,17,9,15,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step174115 : Forces 17 181 19 [1,3,16,0,12,10,0,8,17,9,15,14,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step162783 : Forces 17 181 18 [1,3,16,0,12,10,0,8,17,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174113⟩, True.intro⟩, True.intro⟩, step174114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162784 : Forces 17 181 18 [1,3,16,0,12,10,0,8,0,9,15,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step139056 : Forces 17 181 17 [1,3,16,0,12,10,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162781⟩, True.intro⟩, True.intro⟩, step162782⟩, True.intro⟩, step162783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139057 : Forces 17 181 17 [1,3,0,16,12,10,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139058 : Forces 17 181 17 [1,3,0,0,12,10,16,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139059 : Forces 17 181 17 [1,3,0,0,12,10,0,8,16,9,15,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139060 : Forces 17 181 17 [1,3,0,0,12,10,0,8,0,9,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110107 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139056⟩, step139057⟩, True.intro⟩, True.intro⟩, step139058⟩, True.intro⟩, step139059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110108 : Forces 17 181 16 [1,3,0,0,12,10,0,8,0,9,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98941728e612728f34618830c2),(51,p 0x84d5a8c96941728e610728f34618830c2),(100,p 0x7cc5a8c96941724e610728f34518828c2),(244,p 0x74c5a8c96941524e610728f34518828c2),(99,p 0x74c5a8c96941524e610728f2c518828c2),(300,p 0x64c5a8b94941320e60e728d24418820c2),(191,p 0x325ad45494a088e730b24318818c2),(4,p 0x325ad45494a088e730b1c318818c2),(4,p 0xc96b50a4a488e730b1c318818c2),(144,p 0xc96b50a4a488e73091c318818c2),(78,p 0x5ad625290e73891c318818c2),(27,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step88688 : Forces 17 181 15 [1,3,0,0,12,10,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110103⟩, step110104⟩, True.intro⟩, True.intro⟩, step110105⟩, True.intro⟩, step110106⟩, True.intro⟩, step110107⟩, True.intro⟩, step110108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88689 : Forces 17 181 15 [1,3,0,0,12,10,0,8,0,9,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96941524e610728f34518828c2),(1,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71464 : Forces 17 181 14 [1,3,0,0,12,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88683⟩, step88684⟩, True.intro⟩, True.intro⟩, step88685⟩, True.intro⟩, step88686⟩, True.intro⟩, step88687⟩, step88688⟩, step88689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52886 : Forces 17 181 13 [1,3,0,0,12,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71464
  decide +kernel

theorem step52887 : Forces 17 181 13 [1,3,0,0,0,10,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x86184e5a8c98940b49c524c4d134618830c2),(741,p 0x42eb262d45ca4a04a4e3cd24418820c2),(370,p 0x6d95cb5a84a523491c318818c2),(371,p 0x6318)] ?_
  decide +kernel

theorem step52888 : Forces 17 181 13 [1,3,0,0,0,10,0,8,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x86184d5a862d231682e51cc4cf34618830c2),(667,p 0x42eb262d42d692641cc3cd24418820c2),(222,p 0x6d95cb5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step88690 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88691 : Forces 17 181 15 [1,3,14,0,0,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step88692 : Forces 17 181 15 [1,3,0,14,0,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x430a0c58e628c98941728e622414834618830c2),(465,p 0x42d98c58c628b94941320e61e314824418820c2),(233,p 0x42d98c58c628b94941120e61a314824418820c2),(232,p 0x318c0e738529418c6)] ?_
  decide +kernel

theorem step110109 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110110 : Forces 17 181 16 [1,3,15,0,14,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110111 : Forces 17 181 16 [1,3,0,15,14,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step110112 : Forces 17 181 16 [1,3,0,0,14,10,15,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c731464c4a05a4e292612929134618830c2),(277,p 0x85b318b18c517292812938d24418820c2),(278,p 0x1d318c1294891c318818c2),(278,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step110113 : Forces 17 181 16 [1,3,0,0,14,10,0,8,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step110114 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step110115 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88693 : Forces 17 181 15 [1,3,0,0,14,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110110⟩, step110111⟩, True.intro⟩, True.intro⟩, step110112⟩, True.intro⟩, step110113⟩, True.intro⟩, True.intro⟩, step110114⟩, step110115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110116 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step110117 : Forces 17 181 16 [1,3,15,0,0,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step139061 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step139062 : Forces 17 181 17 [1,3,16,15,0,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step162785 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162786 : Forces 17 181 18 [1,3,17,15,16,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162787 : Forces 17 181 18 [1,3,0,15,16,10,14,8,17,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step174116 : Forces 17 181 19 [1,3,0,15,16,10,14,8,0,9,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174117 : Forces 17 181 19 [1,3,18,15,16,10,14,8,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step174118 : Forces 17 181 19 [1,3,0,15,16,10,14,8,18,9,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step174119 : Forces 17 181 19 [1,3,0,15,16,10,14,8,0,9,12,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162788 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162789 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,12,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step139063 : Forces 17 181 17 [1,3,0,15,16,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162787⟩, True.intro⟩, True.intro⟩, step162788⟩, step162789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139064 : Forces 17 181 17 [1,3,0,15,0,10,14,8,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step162790 : Forces 17 181 18 [1,3,0,15,0,10,14,8,0,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162791 : Forces 17 181 18 [1,3,17,15,0,10,14,8,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162792 : Forces 17 181 18 [1,3,0,15,17,10,14,8,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step162793 : Forces 17 181 18 [1,3,0,15,0,10,14,8,17,9,12,16,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8506b0835639aa26414834618830c2),(416,p 0x2135ac1e314824418820c2),(417,p 0x2135ac1e294824418820c2)] ?_
  decide +kernel

theorem step162794 : Forces 17 181 18 [1,3,0,15,0,10,14,8,0,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step139065 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162791⟩, True.intro⟩, step162792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139066 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step110118 : Forces 17 181 16 [1,3,0,15,0,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139062⟩, True.intro⟩, step139063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139064⟩, True.intro⟩, True.intro⟩, step139065⟩, step139066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110119 : Forces 17 181 16 [1,3,0,0,15,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c731464c4a05a4e292612929134618830c2),(277,p 0x85b318b18c517292812938d24418820c2),(278,p 0x1d318c1294891c318818c2),(278,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step110120 : Forces 17 181 16 [1,3,0,0,0,10,14,8,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step139067 : Forces 17 181 17 [1,3,0,0,0,10,14,8,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step139068 : Forces 17 181 17 [1,3,16,0,0,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step162795 : Forces 17 181 18 [1,3,0,16,0,10,14,8,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162796 : Forces 17 181 18 [1,3,17,16,0,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step162797 : Forces 17 181 18 [1,3,0,16,17,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162798 : Forces 17 181 18 [1,3,0,16,0,10,14,8,17,9,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8506b0835639aa26414834618830c2),(416,p 0x2135ac1e314824418820c2),(417,p 0x2135ac1e294824418820c2)] ?_
  decide +kernel

theorem step162799 : Forces 17 181 18 [1,3,0,16,0,10,14,8,0,9,12,15,17,6,5,2] [] Required := by
  refine collision 5 8 11 13 32 ?_
  decide +kernel

theorem step139069 : Forces 17 181 17 [1,3,0,16,0,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162796⟩, True.intro⟩, step162797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139070 : Forces 17 181 17 [1,3,0,0,16,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step139071 : Forces 17 181 17 [1,3,0,0,0,10,14,8,16,9,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step139072 : Forces 17 181 17 [1,3,0,0,0,10,14,8,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110121 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139068⟩, step139069⟩, step139070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110122 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88694 : Forces 17 181 15 [1,3,0,0,0,10,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110117⟩, step110118⟩, step110119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110120⟩, True.intro⟩, True.intro⟩, step110121⟩, step110122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88695 : Forces 17 181 15 [1,3,0,0,0,10,0,8,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(106,p 0x430a0c5906286b1231882e51cc4d134618830c2),(370,p 0x430a0c58e628631231882e51cc4d134618830c2),(212,p 0x10b66316318a2641cc3cd24418820c2),(106,p 0x10b66316318a2641cc34d24418820c2),(211,p 0x10b66316318a2641cc34b24418820c2),(53,p 0x6d9318b2239cc3491c318818c2),(318,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step110123 : Forces 17 181 16 [1,3,0,0,0,10,0,8,0,9,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step110124 : Forces 17 181 16 [1,3,15,0,0,10,0,8,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step110125 : Forces 17 181 16 [1,3,0,15,0,10,0,8,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10000 [(606,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(303,p 0x84d6b0b94941120e61a294824418820c2),(152,p 0x12948739c294a1c318818c2),(454,p 0x25290e738529418c6)] ?_
  decide +kernel

theorem step110126 : Forces 17 181 16 [1,3,0,0,15,10,0,8,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step139073 : Forces 17 181 17 [1,3,0,0,0,10,15,8,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step139074 : Forces 17 181 17 [1,3,16,0,0,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step162800 : Forces 17 181 18 [1,3,0,16,0,10,15,8,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162801 : Forces 17 181 18 [1,3,17,16,0,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162802 : Forces 17 181 18 [1,3,0,16,17,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step162803 : Forces 17 181 18 [1,3,0,16,0,10,15,8,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162804 : Forces 17 181 18 [1,3,0,16,0,10,15,8,0,9,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step139075 : Forces 17 181 17 [1,3,0,16,0,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162801⟩, True.intro⟩, step162802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139076 : Forces 17 181 17 [1,3,0,0,16,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step139077 : Forces 17 181 17 [1,3,0,0,0,10,15,8,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step139078 : Forces 17 181 17 [1,3,0,0,0,10,15,8,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49c524c4cf34618830c2),(4,p 0xc96940b49c524c44f34618830c2),(12,p 0xc96940a49c4a4c44f34518828c2),(8,p 0x5ca4a04a4e3cb24418820c2),(4,p 0x52523491c318818c2),(2,p 0x4a522c91c318818c2)] ?_
  decide +kernel

theorem step110127 : Forces 17 181 16 [1,3,0,0,0,10,15,8,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139074⟩, step139075⟩, step139076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110128 : Forces 17 181 16 [1,3,0,0,0,10,0,8,15,9,12,14,0,6,5,2] [] Required := by
  refine priced 10005 [(502,p 0x8506b0835639aa2e51cc4d134618830c2),(92,p 0x8506b0835639aa2e51cc44f34618830c2),(274,p 0x2139ac2641cc34b24418820c2),(45,p 0x35ad2239cc3491c318818c2),(366,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step110129 : Forces 17 181 16 [1,3,0,0,0,10,0,8,0,9,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88696 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110124⟩, step110125⟩, step110126⟩, True.intro⟩, step110127⟩, True.intro⟩, step110128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88697 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x21418b1cc5192d282e51cc44f34618830c2),(666,p 0x18c61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step71465 : Forces 17 181 14 [1,3,0,0,0,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88691⟩, step88692⟩, step88693⟩, True.intro⟩, step88694⟩, True.intro⟩, step88695⟩, True.intro⟩, True.intro⟩, step88696⟩, step88697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52889 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71465
  decide +kernel

end Pure17L181
