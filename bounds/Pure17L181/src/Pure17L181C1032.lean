import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89370 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89371 : Forces 17 181 15 [1,3,14,0,9,0,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step89372 : Forces 17 181 15 [1,3,0,14,9,0,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x430ba6ad431692e520e4c8314398834518828c2),(454,p 0x430b662d431692e520e4c831439882c518828c2),(152,p 0x42eb262d42d692a4a0e44731439882c518828c2),(303,p 0xb5ac318c)] ?_
  decide +kernel

theorem step111411 : Forces 17 181 16 [1,3,0,0,9,14,10,0,12,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111412 : Forces 17 181 16 [1,3,15,0,9,14,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step111413 : Forces 17 181 16 [1,3,0,15,9,14,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step111414 : Forces 17 181 16 [1,3,0,0,9,14,10,15,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x430b662d4316916b40f2c518828c2),(417,p 0x216592d6a16b48b1c318818c2),(417,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step111415 : Forces 17 181 16 [1,3,0,0,9,14,10,0,12,8,15,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step140741 : Forces 17 181 17 [1,3,0,0,9,14,10,0,12,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140742 : Forces 17 181 17 [1,3,16,0,9,14,10,0,12,8,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140743 : Forces 17 181 17 [1,3,0,16,9,14,10,0,12,8,0,15,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step140744 : Forces 17 181 17 [1,3,0,0,9,14,10,16,12,8,0,15,0,6,5,2] [] Required := by
  refine priced 10000 [(926,p 0x2141ac3662d4316916b40f2c518828c2),(185,p 0x109ad6192d6a16b48b1c318818c2),(370,p 0xe6b4b96b5091c318818c2),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step140745 : Forces 17 181 17 [1,3,0,0,9,14,10,0,12,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step140746 : Forces 17 181 17 [1,3,0,0,9,14,10,0,12,8,0,15,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step111416 : Forces 17 181 16 [1,3,0,0,9,14,10,0,12,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140742⟩, step140743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140744⟩, True.intro⟩, True.intro⟩, step140745⟩, True.intro⟩, step140746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111417 : Forces 17 181 16 [1,3,0,0,9,14,10,0,12,8,0,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10ba6ad431692e520e250610828f34518828c2),(1,p 0x195cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step89373 : Forces 17 181 15 [1,3,0,0,9,14,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111412⟩, step111413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111414⟩, True.intro⟩, True.intro⟩, step111415⟩, step111416⟩, step111417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89374 : Forces 17 181 15 [1,3,0,0,9,0,10,14,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step111418 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111419 : Forces 17 181 16 [1,3,15,0,9,0,10,0,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step111420 : Forces 17 181 16 [1,3,0,15,9,0,10,0,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c631431892e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step111421 : Forces 17 181 16 [1,3,0,0,9,15,10,0,12,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step111422 : Forces 17 181 16 [1,3,0,0,9,0,10,15,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140747 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140748 : Forces 17 181 17 [1,3,16,0,9,0,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140749 : Forces 17 181 17 [1,3,0,16,9,0,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x42835835ab2e520e4c831439882c518828c2),(370,p 0x42835835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step164084 : Forces 17 181 18 [1,3,0,0,9,16,10,0,12,8,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step164085 : Forces 17 181 18 [1,3,17,0,9,16,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164086 : Forces 17 181 18 [1,3,0,17,9,16,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164087 : Forces 17 181 18 [1,3,0,0,9,16,10,17,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step164088 : Forces 17 181 18 [1,3,0,0,9,16,10,0,12,8,14,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290612828f34618830c2),(4,p 0x2e5a0e290610828f34618830c2),(12,p 0x2e520e250610828f34518828c2),(8,p 0x15250710830b24418820c2),(4,p 0x89083891c318818c2),(2,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step140750 : Forces 17 181 17 [1,3,0,0,9,16,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164085⟩, step164086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164089 : Forces 17 181 18 [1,3,0,0,9,0,10,16,12,8,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164090 : Forces 17 181 18 [1,3,17,0,9,0,10,16,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164091 : Forces 17 181 18 [1,3,0,17,9,0,10,16,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164092 : Forces 17 181 18 [1,3,0,0,9,17,10,16,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step164093 : Forces 17 181 18 [1,3,0,0,9,0,10,16,12,8,14,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step140751 : Forces 17 181 17 [1,3,0,0,9,0,10,16,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164090⟩, step164091⟩, True.intro⟩, step164092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140752 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step111423 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140748⟩, step140749⟩, True.intro⟩, step140750⟩, True.intro⟩, step140751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111424 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,14,0,15,6,5,2] [] Required := by
  refine priced 10002 [(97,p 0x10a0c590628731264b41ca94629134618830c2),(680,p 0x109cc58d62863125ca41c990628f34518828c2),(485,p 0x63184c841c78c628b1c318818c2),(194,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step89375 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111419⟩, step111420⟩, True.intro⟩, step111421⟩, True.intro⟩, step111422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111423⟩, step111424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111425 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step111426 : Forces 17 181 16 [1,3,15,0,9,0,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step111427 : Forces 17 181 16 [1,3,0,15,9,0,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step140753 : Forces 17 181 17 [1,3,0,0,9,15,10,0,12,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140754 : Forces 17 181 17 [1,3,16,0,9,15,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140755 : Forces 17 181 17 [1,3,0,16,9,15,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step140756 : Forces 17 181 17 [1,3,0,0,9,15,10,16,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(926,p 0x2141ac3662d4316916b40f2c518828c2),(185,p 0x109ad6192d6a16b48b1c318818c2),(370,p 0xe6b4b96b5091c318818c2),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step140757 : Forces 17 181 17 [1,3,0,0,9,15,10,0,12,8,16,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step140758 : Forces 17 181 17 [1,3,0,0,9,15,10,0,12,8,0,14,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step111428 : Forces 17 181 16 [1,3,0,0,9,15,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140754⟩, step140755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140756⟩, True.intro⟩, True.intro⟩, step140757⟩, True.intro⟩, step140758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111429 : Forces 17 181 16 [1,3,0,0,9,0,10,15,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step140759 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140760 : Forces 17 181 17 [1,3,16,0,9,0,10,0,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140761 : Forces 17 181 17 [1,3,0,16,9,0,10,0,12,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x42835835ab2e520e4c831439882c518828c2),(370,p 0x42835835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step140762 : Forces 17 181 17 [1,3,0,0,9,16,10,0,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step164094 : Forces 17 181 18 [1,3,0,0,9,0,10,16,12,8,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164095 : Forces 17 181 18 [1,3,17,0,9,0,10,16,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164096 : Forces 17 181 18 [1,3,0,17,9,0,10,16,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164097 : Forces 17 181 18 [1,3,0,0,9,17,10,16,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step164098 : Forces 17 181 18 [1,3,0,0,9,0,10,16,12,8,15,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step140763 : Forces 17 181 17 [1,3,0,0,9,0,10,16,12,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164095⟩, step164096⟩, True.intro⟩, step164097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140764 : Forces 17 181 17 [1,3,0,0,9,0,10,0,12,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step111430 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140760⟩, step140761⟩, True.intro⟩, step140762⟩, True.intro⟩, step140763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111431 : Forces 17 181 16 [1,3,0,0,9,0,10,0,12,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a862d264b41ca92628f34618830c2),(51,p 0x84d5a862d25cb41ca90628f34618830c2),(100,p 0x7cc5a862d25cb41c990628f34518828c2),(244,p 0x74c5a862d25ca41c990628f34518828c2),(99,p 0x74c5a862d25ca41c990628f2c518828c2),(300,p 0x64c5a85ad254941c88e628d24418820c2),(191,p 0x325ad44c841c78c628b24318818c2),(4,p 0x325ad44c841c78c628b1c318818c2),(4,p 0x325ad444841c78c628b1c318818c2),(144,p 0x325ad444841c78c62891c318818c2),(78,p 0x5ad621080c63091c318818c2),(27,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step89376 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111426⟩, step111427⟩, True.intro⟩, step111428⟩, True.intro⟩, step111429⟩, True.intro⟩, True.intro⟩, step111430⟩, True.intro⟩, step111431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89377 : Forces 17 181 15 [1,3,0,0,9,0,10,0,12,8,0,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71550 : Forces 17 181 14 [1,3,0,0,9,0,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89371⟩, step89372⟩, True.intro⟩, step89373⟩, True.intro⟩, step89374⟩, True.intro⟩, True.intro⟩, step89375⟩, step89376⟩, step89377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53194 : Forces 17 181 13 [1,3,0,0,9,0,10,0,12,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71550
  decide +kernel

theorem step89378 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step89379 : Forces 17 181 15 [1,3,14,0,9,0,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step89380 : Forces 17 181 15 [1,3,0,14,9,0,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(185,p 0x430a0c590628cb25a0e54931441883c718838c2),(741,p 0x4309ac58c628cae520e44831439882c518828c2),(185,p 0x3a631855121071e318a1c318818c2),(185,p 0x4c8420318c)] ?_
  decide +kernel

theorem step89381 : Forces 17 181 15 [1,3,0,0,9,14,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step111432 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step111433 : Forces 17 181 16 [1,3,15,0,9,0,10,14,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step111434 : Forces 17 181 16 [1,3,0,15,9,0,10,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step111435 : Forces 17 181 16 [1,3,0,0,9,15,10,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step140765 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step140766 : Forces 17 181 17 [1,3,16,0,9,0,10,14,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step140767 : Forces 17 181 17 [1,3,0,16,9,0,10,14,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step140768 : Forces 17 181 17 [1,3,0,0,9,16,10,14,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step164099 : Forces 17 181 18 [1,3,0,0,9,0,10,14,15,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164100 : Forces 17 181 18 [1,3,17,0,9,0,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174560 : Forces 17 181 19 [1,3,0,17,9,0,10,14,15,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step174561 : Forces 17 181 19 [1,3,18,17,9,0,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step174562 : Forces 17 181 19 [1,3,0,17,9,18,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step174563 : Forces 17 181 19 [1,3,0,17,9,0,10,14,15,8,12,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164101 : Forces 17 181 18 [1,3,0,17,9,0,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174561⟩, True.intro⟩, True.intro⟩, step174562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164102 : Forces 17 181 18 [1,3,0,0,9,17,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step164103 : Forces 17 181 18 [1,3,0,0,9,0,10,14,15,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step140769 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164100⟩, step164101⟩, True.intro⟩, step164102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140770 : Forces 17 181 17 [1,3,0,0,9,0,10,14,15,8,12,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111436 : Forces 17 181 16 [1,3,0,0,9,0,10,14,15,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140766⟩, step140767⟩, True.intro⟩, step140768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140769⟩, step140770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140771 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step140772 : Forces 17 181 17 [1,3,16,0,9,0,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164104 : Forces 17 181 18 [1,3,0,16,9,0,10,14,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step164105 : Forces 17 181 18 [1,3,17,16,9,0,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164106 : Forces 17 181 18 [1,3,0,16,9,17,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164107 : Forces 17 181 18 [1,3,0,16,9,0,10,14,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164108 : Forces 17 181 18 [1,3,0,16,9,0,10,14,0,8,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step140773 : Forces 17 181 17 [1,3,0,16,9,0,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164105⟩, True.intro⟩, True.intro⟩, step164106⟩, True.intro⟩, True.intro⟩, step164107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140774 : Forces 17 181 17 [1,3,0,0,9,16,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step140775 : Forces 17 181 17 [1,3,0,0,9,0,10,14,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step140776 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111437 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140772⟩, step140773⟩, True.intro⟩, step140774⟩, True.intro⟩, True.intro⟩, step140775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111438 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89382 : Forces 17 181 15 [1,3,0,0,9,0,10,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111433⟩, step111434⟩, True.intro⟩, step111435⟩, True.intro⟩, True.intro⟩, step111436⟩, True.intro⟩, True.intro⟩, step111437⟩, step111438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111439 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111440 : Forces 17 181 16 [1,3,15,0,9,0,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step140777 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140778 : Forces 17 181 17 [1,3,16,15,9,0,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164109 : Forces 17 181 18 [1,3,0,15,9,16,10,0,14,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step164110 : Forces 17 181 18 [1,3,17,15,9,16,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174564 : Forces 17 181 19 [1,3,0,15,9,16,10,17,14,8,12,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step174565 : Forces 17 181 19 [1,3,18,15,9,16,10,17,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174566 : Forces 17 181 19 [1,3,0,15,9,16,10,17,14,8,12,18,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step174567 : Forces 17 181 19 [1,3,0,15,9,16,10,17,14,8,12,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164111 : Forces 17 181 18 [1,3,0,15,9,16,10,17,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step174564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174566⟩, step174567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174568 : Forces 17 181 19 [1,3,0,15,9,16,10,0,14,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174569 : Forces 17 181 19 [1,3,18,15,9,16,10,0,14,8,12,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step174570 : Forces 17 181 19 [1,3,0,15,9,16,10,18,14,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step174571 : Forces 17 181 19 [1,3,0,15,9,16,10,0,14,8,12,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step164112 : Forces 17 181 18 [1,3,0,15,9,16,10,0,14,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164113 : Forces 17 181 18 [1,3,0,15,9,16,10,0,14,8,12,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step140779 : Forces 17 181 17 [1,3,0,15,9,16,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164112⟩, step164113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140780 : Forces 17 181 17 [1,3,0,15,9,0,10,16,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step140781 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,8,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step140782 : Forces 17 181 17 [1,3,0,15,9,0,10,0,14,8,12,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111441 : Forces 17 181 16 [1,3,0,15,9,0,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140778⟩, True.intro⟩, True.intro⟩, step140779⟩, True.intro⟩, step140780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140781⟩, step140782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111442 : Forces 17 181 16 [1,3,0,0,9,15,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step140783 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step140784 : Forces 17 181 17 [1,3,16,0,9,0,10,15,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step140785 : Forces 17 181 17 [1,3,0,16,9,0,10,15,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140786 : Forces 17 181 17 [1,3,0,0,9,16,10,15,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step164114 : Forces 17 181 18 [1,3,0,0,9,0,10,15,14,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164115 : Forces 17 181 18 [1,3,17,0,9,0,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174572 : Forces 17 181 19 [1,3,0,17,9,0,10,15,14,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step174573 : Forces 17 181 19 [1,3,18,17,9,0,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174574 : Forces 17 181 19 [1,3,0,17,9,18,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step174575 : Forces 17 181 19 [1,3,0,17,9,0,10,15,14,8,12,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164116 : Forces 17 181 18 [1,3,0,17,9,0,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174573⟩, True.intro⟩, True.intro⟩, step174574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164117 : Forces 17 181 18 [1,3,0,0,9,17,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step164118 : Forces 17 181 18 [1,3,0,0,9,0,10,15,14,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step140787 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164115⟩, step164116⟩, True.intro⟩, step164117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140788 : Forces 17 181 17 [1,3,0,0,9,0,10,15,14,8,12,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111443 : Forces 17 181 16 [1,3,0,0,9,0,10,15,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140784⟩, step140785⟩, True.intro⟩, step140786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140787⟩, step140788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140789 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140790 : Forces 17 181 17 [1,3,16,0,9,0,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164119 : Forces 17 181 18 [1,3,0,16,9,0,10,0,14,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step164120 : Forces 17 181 18 [1,3,17,16,9,0,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164121 : Forces 17 181 18 [1,3,0,16,9,17,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164122 : Forces 17 181 18 [1,3,0,16,9,0,10,17,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164123 : Forces 17 181 18 [1,3,0,16,9,0,10,0,14,8,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step140791 : Forces 17 181 17 [1,3,0,16,9,0,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164120⟩, True.intro⟩, True.intro⟩, step164121⟩, True.intro⟩, step164122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140792 : Forces 17 181 17 [1,3,0,0,9,16,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164124 : Forces 17 181 18 [1,3,0,0,9,0,10,16,14,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164125 : Forces 17 181 18 [1,3,17,0,9,0,10,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164126 : Forces 17 181 18 [1,3,0,17,9,0,10,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164127 : Forces 17 181 18 [1,3,0,0,9,17,10,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164128 : Forces 17 181 18 [1,3,0,0,9,0,10,16,14,8,12,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step140793 : Forces 17 181 17 [1,3,0,0,9,0,10,16,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164125⟩, step164126⟩, True.intro⟩, step164127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140794 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111444 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140790⟩, step140791⟩, True.intro⟩, step140792⟩, True.intro⟩, step140793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111445 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,12,0,15,6,5,2] [] Required := by
  refine priced 10002 [(97,p 0x10a0c590628731264b41ca94629134618830c2),(680,p 0x109cc58d62863125ca41c990628f34518828c2),(485,p 0x63184c841c78c628b1c318818c2),(194,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step89383 : Forces 17 181 15 [1,3,0,0,9,0,10,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111440⟩, step111441⟩, True.intro⟩, step111442⟩, True.intro⟩, step111443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111444⟩, step111445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111446 : Forces 17 181 16 [1,3,0,0,9,0,10,0,0,8,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step111447 : Forces 17 181 16 [1,3,15,0,9,0,10,0,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step111448 : Forces 17 181 16 [1,3,0,15,9,0,10,0,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 9996 [(208,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(729,p 0x10a0d60d6accae520e44831439882c518828c2),(105,p 0x6b5a55121071e318a1c318818c2),(104,p 0x8420318c)] ?_
  decide +kernel

theorem step111449 : Forces 17 181 16 [1,3,0,0,9,15,10,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step140795 : Forces 17 181 17 [1,3,0,0,9,0,10,15,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step140796 : Forces 17 181 17 [1,3,16,0,9,0,10,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step140797 : Forces 17 181 17 [1,3,0,16,9,0,10,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140798 : Forces 17 181 17 [1,3,0,0,9,16,10,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step164129 : Forces 17 181 18 [1,3,0,0,9,0,10,15,16,8,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164130 : Forces 17 181 18 [1,3,17,0,9,0,10,15,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164131 : Forces 17 181 18 [1,3,0,17,9,0,10,15,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164132 : Forces 17 181 18 [1,3,0,0,9,17,10,15,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164133 : Forces 17 181 18 [1,3,0,0,9,0,10,15,16,8,12,14,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 31 ?_
  decide +kernel

theorem step140799 : Forces 17 181 17 [1,3,0,0,9,0,10,15,16,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164130⟩, step164131⟩, True.intro⟩, step164132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140800 : Forces 17 181 17 [1,3,0,0,9,0,10,15,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step111450 : Forces 17 181 16 [1,3,0,0,9,0,10,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140796⟩, step140797⟩, True.intro⟩, step140798⟩, True.intro⟩, True.intro⟩, step140799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140801 : Forces 17 181 17 [1,3,0,0,9,0,10,0,15,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140802 : Forces 17 181 17 [1,3,16,0,9,0,10,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step140803 : Forces 17 181 17 [1,3,0,16,9,0,10,0,15,8,12,14,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x10a0d6106ac835435a932620e54a31441883c718838c2),(1,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(7,p 0x42835835ab2e520e44831439882c518828c2),(2,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step140804 : Forces 17 181 17 [1,3,0,0,9,16,10,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step140805 : Forces 17 181 17 [1,3,0,0,9,0,10,16,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step140806 : Forces 17 181 17 [1,3,0,0,9,0,10,0,15,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step111451 : Forces 17 181 16 [1,3,0,0,9,0,10,0,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140802⟩, step140803⟩, True.intro⟩, step140804⟩, True.intro⟩, step140805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111452 : Forces 17 181 16 [1,3,0,0,9,0,10,0,0,8,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89384 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111447⟩, step111448⟩, True.intro⟩, step111449⟩, True.intro⟩, step111450⟩, step111451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89385 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71551 : Forces 17 181 14 [1,3,0,0,9,0,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89379⟩, step89380⟩, True.intro⟩, step89381⟩, True.intro⟩, step89382⟩, step89383⟩, True.intro⟩, True.intro⟩, step89384⟩, step89385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53195 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71551
  decide +kernel

end Pure17L181
