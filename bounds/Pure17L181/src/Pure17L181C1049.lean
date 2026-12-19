import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89634 : Forces 17 181 15 [1,3,0,0,10,0,9,0,12,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89635 : Forces 17 181 15 [1,3,14,0,10,0,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step89636 : Forces 17 181 15 [1,3,0,14,10,0,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(270,p 0x430ba6ad431692e520e4c8314398834518828c2),(541,p 0x430b662d431692e520e4c831439882c518828c2),(270,p 0x430b262d431692a520e44731439882c518828c2),(541,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112069 : Forces 17 181 16 [1,3,0,0,10,14,9,0,12,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step112070 : Forces 17 181 16 [1,3,15,0,10,14,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step112071 : Forces 17 181 16 [1,3,0,15,10,14,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10c2d98b50c5a4b948389418420a2c518828c2),(555,p 0x8616cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step112072 : Forces 17 181 16 [1,3,0,0,10,14,9,15,12,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step112073 : Forces 17 181 16 [1,3,0,0,10,14,9,0,12,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141689 : Forces 17 181 17 [1,3,0,0,10,14,9,0,12,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141690 : Forces 17 181 17 [1,3,16,0,10,14,9,0,12,8,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141691 : Forces 17 181 17 [1,3,0,16,10,14,9,0,12,8,0,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step141692 : Forces 17 181 17 [1,3,0,0,10,14,9,16,12,8,0,15,0,6,5,2] [] Required := by
  refine priced 10000 [(926,p 0x2141ac3662d4316916b40f2c518828c2),(185,p 0x109ad6192d6a16b48b1c318818c2),(370,p 0xe6b4b96b5091c318818c2),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step141693 : Forces 17 181 17 [1,3,0,0,10,14,9,0,12,8,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141694 : Forces 17 181 17 [1,3,0,0,10,14,9,0,12,8,0,15,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step112074 : Forces 17 181 16 [1,3,0,0,10,14,9,0,12,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141690⟩, step141691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141692⟩, True.intro⟩, True.intro⟩, step141693⟩, True.intro⟩, step141694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112075 : Forces 17 181 16 [1,3,0,0,10,14,9,0,12,8,0,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10ba6ad431692e520e250610828f34518828c2),(1,p 0x195cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step89637 : Forces 17 181 15 [1,3,0,0,10,14,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112070⟩, step112071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112072⟩, True.intro⟩, True.intro⟩, step112073⟩, step112074⟩, step112075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89638 : Forces 17 181 15 [1,3,0,0,10,0,9,14,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step112076 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step112077 : Forces 17 181 16 [1,3,15,0,10,0,9,0,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step112078 : Forces 17 181 16 [1,3,0,15,10,0,9,0,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2184d62c631431892e520e4c831439882c518828c2),(370,p 0x2184d62c631431892a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step112079 : Forces 17 181 16 [1,3,0,0,10,15,9,0,12,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step112080 : Forces 17 181 16 [1,3,0,0,10,0,9,15,12,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141695 : Forces 17 181 17 [1,3,0,0,10,0,9,0,12,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141696 : Forces 17 181 17 [1,3,16,0,10,0,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141697 : Forces 17 181 17 [1,3,0,16,10,0,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step164924 : Forces 17 181 18 [1,3,0,0,10,16,9,0,12,8,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step164925 : Forces 17 181 18 [1,3,17,0,10,16,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174847 : Forces 17 181 19 [1,3,0,17,10,16,9,0,12,8,14,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174848 : Forces 17 181 19 [1,3,18,17,10,16,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174849 : Forces 17 181 19 [1,3,0,17,10,16,9,18,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 52 ?_
  decide +kernel

theorem step174850 : Forces 17 181 19 [1,3,0,17,10,16,9,0,12,8,14,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step164926 : Forces 17 181 18 [1,3,0,17,10,16,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164927 : Forces 17 181 18 [1,3,0,0,10,16,9,17,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step164928 : Forces 17 181 18 [1,3,0,0,10,16,9,0,12,8,14,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290612828f34618830c2),(4,p 0x2e5a0e290610828f34618830c2),(12,p 0x2e520e250610828f34518828c2),(8,p 0x15250710830b24418820c2),(4,p 0x89083891c318818c2),(2,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step141698 : Forces 17 181 17 [1,3,0,0,10,16,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164925⟩, step164926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141699 : Forces 17 181 17 [1,3,0,0,10,0,9,16,12,8,14,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step141700 : Forces 17 181 17 [1,3,0,0,10,0,9,0,12,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112081 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141696⟩, step141697⟩, True.intro⟩, step141698⟩, True.intro⟩, step141699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112082 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,14,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89639 : Forces 17 181 15 [1,3,0,0,10,0,9,0,12,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112077⟩, step112078⟩, True.intro⟩, step112079⟩, True.intro⟩, step112080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112081⟩, step112082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112083 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112084 : Forces 17 181 16 [1,3,15,0,10,0,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step112085 : Forces 17 181 16 [1,3,0,15,10,0,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141701 : Forces 17 181 17 [1,3,0,0,10,15,9,0,12,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141702 : Forces 17 181 17 [1,3,16,0,10,15,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141703 : Forces 17 181 17 [1,3,0,16,10,15,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step141704 : Forces 17 181 17 [1,3,0,0,10,15,9,16,12,8,0,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step141705 : Forces 17 181 17 [1,3,0,0,10,15,9,0,12,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141706 : Forces 17 181 17 [1,3,0,0,10,15,9,0,12,8,0,14,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step112086 : Forces 17 181 16 [1,3,0,0,10,15,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141702⟩, step141703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141704⟩, True.intro⟩, True.intro⟩, step141705⟩, True.intro⟩, step141706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112087 : Forces 17 181 16 [1,3,0,0,10,0,9,15,12,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step141707 : Forces 17 181 17 [1,3,0,0,10,0,9,0,12,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141708 : Forces 17 181 17 [1,3,16,0,10,0,9,0,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141709 : Forces 17 181 17 [1,3,0,16,10,0,9,0,12,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141710 : Forces 17 181 17 [1,3,0,0,10,16,9,0,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step141711 : Forces 17 181 17 [1,3,0,0,10,0,9,16,12,8,15,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step141712 : Forces 17 181 17 [1,3,0,0,10,0,9,0,12,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112088 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141708⟩, step141709⟩, True.intro⟩, step141710⟩, True.intro⟩, step141711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112089 : Forces 17 181 16 [1,3,0,0,10,0,9,0,12,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a862d264b41ca92628f34618830c2),(51,p 0x84d5a862d25cb41ca90628f34618830c2),(100,p 0x7cc5a862d25cb41c990628f34518828c2),(244,p 0x74c5a862d25ca41c990628f34518828c2),(99,p 0x74c5a862d25ca41c990628f2c518828c2),(300,p 0x64c5a85ad254941c88e628d24418820c2),(191,p 0x325ad44c841c78c628b24318818c2),(4,p 0x325ad44c841c78c628b1c318818c2),(4,p 0x325ad444841c78c628b1c318818c2),(144,p 0x325ad444841c78c62891c318818c2),(78,p 0x5ad621080c63091c318818c2),(27,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step89640 : Forces 17 181 15 [1,3,0,0,10,0,9,0,12,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112084⟩, step112085⟩, True.intro⟩, step112086⟩, True.intro⟩, step112087⟩, True.intro⟩, True.intro⟩, step112088⟩, True.intro⟩, step112089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89641 : Forces 17 181 15 [1,3,0,0,10,0,9,0,12,8,0,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71583 : Forces 17 181 14 [1,3,0,0,10,0,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89635⟩, step89636⟩, True.intro⟩, step89637⟩, True.intro⟩, step89638⟩, True.intro⟩, True.intro⟩, step89639⟩, step89640⟩, step89641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53293 : Forces 17 181 13 [1,3,0,0,10,0,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71583
  decide +kernel

theorem step89642 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step89643 : Forces 17 181 15 [1,3,14,0,10,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step112090 : Forces 17 181 16 [1,3,0,14,10,0,9,0,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112091 : Forces 17 181 16 [1,3,15,14,10,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831465931072e518a24c41061873083982),(46,p 0x2185062c831465931072a498a20c40e61863083182),(2,p 0x2185062c7b146592d072a498a20c40e61863083182),(78,p 0x2185062c6b146572d072a418a1cc40c61863083182),(321,p 0x861418b18c5195ca41c99062873103186),(379,p 0x42f98c58c628baa4a0e4473143188),(81,p 0x216cc62c63145d5250722398a),(308,p 0x10b263165d521071e398a),(14,p 0x3663184d121071e318a),(29,p 0x3663184c8420318c),(754,p 0x63184c8420318c),(224,p 0x18c608420318c)] ?_
  decide +kernel

theorem step112092 : Forces 17 181 16 [1,3,0,14,10,15,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step112093 : Forces 17 181 16 [1,3,0,14,10,0,9,15,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step141713 : Forces 17 181 17 [1,3,0,14,10,0,9,0,15,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141714 : Forces 17 181 17 [1,3,16,14,10,0,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141715 : Forces 17 181 17 [1,3,0,14,10,16,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step141716 : Forces 17 181 17 [1,3,0,14,10,0,9,16,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step141717 : Forces 17 181 17 [1,3,0,14,10,0,9,0,15,8,12,16,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x10a0d6106ac835435a932620e54a31441883c718838c2),(1,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(7,p 0x42835835ab2e520e44831439882c518828c2),(2,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step141718 : Forces 17 181 17 [1,3,0,14,10,0,9,0,15,8,12,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step112094 : Forces 17 181 16 [1,3,0,14,10,0,9,0,15,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141714⟩, True.intro⟩, True.intro⟩, step141715⟩, True.intro⟩, step141716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141717⟩, step141718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112095 : Forces 17 181 16 [1,3,0,14,10,0,9,0,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 9996 [(208,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(729,p 0x10a0d60d6accae520e44831439882c518828c2),(105,p 0x6b5a55121071e318a1c318818c2),(104,p 0x8420318c)] ?_
  decide +kernel

theorem step112096 : Forces 17 181 16 [1,3,0,14,10,0,9,0,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628cae5a0e548314418834618830c2),(667,p 0x109ac58c628bae520e44731439882c518828c2),(333,p 0x4c8420318c)] ?_
  decide +kernel

theorem step89644 : Forces 17 181 15 [1,3,0,14,10,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112091⟩, True.intro⟩, True.intro⟩, step112092⟩, True.intro⟩, step112093⟩, step112094⟩, True.intro⟩, True.intro⟩, step112095⟩, step112096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89645 : Forces 17 181 15 [1,3,0,0,10,14,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step112097 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112098 : Forces 17 181 16 [1,3,15,0,10,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step141719 : Forces 17 181 17 [1,3,0,15,10,0,9,14,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141720 : Forces 17 181 17 [1,3,16,15,10,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141721 : Forces 17 181 17 [1,3,0,15,10,16,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step141722 : Forces 17 181 17 [1,3,0,15,10,0,9,14,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step164929 : Forces 17 181 18 [1,3,0,15,10,0,9,14,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step164930 : Forces 17 181 18 [1,3,17,15,10,0,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step164931 : Forces 17 181 18 [1,3,0,15,10,17,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step164932 : Forces 17 181 18 [1,3,0,15,10,0,9,14,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164933 : Forces 17 181 18 [1,3,0,15,10,0,9,14,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141723 : Forces 17 181 17 [1,3,0,15,10,0,9,14,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164930⟩, True.intro⟩, True.intro⟩, step164931⟩, True.intro⟩, True.intro⟩, step164932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141724 : Forces 17 181 17 [1,3,0,15,10,0,9,14,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112099 : Forces 17 181 16 [1,3,0,15,10,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141720⟩, True.intro⟩, True.intro⟩, step141721⟩, True.intro⟩, True.intro⟩, step141722⟩, True.intro⟩, True.intro⟩, step141723⟩, step141724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112100 : Forces 17 181 16 [1,3,0,0,10,15,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(513,p 0x1d318c14948b1c318818c2),(256,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step112101 : Forces 17 181 16 [1,3,0,0,10,0,9,14,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step141725 : Forces 17 181 17 [1,3,0,0,10,0,9,14,0,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141726 : Forces 17 181 17 [1,3,16,0,10,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164934 : Forces 17 181 18 [1,3,0,16,10,0,9,14,0,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step164935 : Forces 17 181 18 [1,3,17,16,10,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164936 : Forces 17 181 18 [1,3,0,16,10,17,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174851 : Forces 17 181 19 [1,3,0,16,10,0,9,14,17,8,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step174852 : Forces 17 181 19 [1,3,18,16,10,0,9,14,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174853 : Forces 17 181 19 [1,3,0,16,10,18,9,14,17,8,12,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step174854 : Forces 17 181 19 [1,3,0,16,10,0,9,14,17,8,12,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164937 : Forces 17 181 18 [1,3,0,16,10,0,9,14,17,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174852⟩, True.intro⟩, True.intro⟩, step174853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164938 : Forces 17 181 18 [1,3,0,16,10,0,9,14,0,8,12,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141727 : Forces 17 181 17 [1,3,0,16,10,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164935⟩, True.intro⟩, True.intro⟩, step164936⟩, True.intro⟩, True.intro⟩, step164937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141728 : Forces 17 181 17 [1,3,0,0,10,16,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164939 : Forces 17 181 18 [1,3,0,0,10,0,9,14,16,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164940 : Forces 17 181 18 [1,3,17,0,10,0,9,14,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164941 : Forces 17 181 18 [1,3,0,17,10,0,9,14,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step164942 : Forces 17 181 18 [1,3,0,0,10,17,9,14,16,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step164943 : Forces 17 181 18 [1,3,0,0,10,0,9,14,16,8,12,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141729 : Forces 17 181 17 [1,3,0,0,10,0,9,14,16,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164940⟩, step164941⟩, True.intro⟩, step164942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141730 : Forces 17 181 17 [1,3,0,0,10,0,9,14,0,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112102 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141726⟩, step141727⟩, True.intro⟩, step141728⟩, True.intro⟩, True.intro⟩, step141729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112103 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89646 : Forces 17 181 15 [1,3,0,0,10,0,9,14,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112098⟩, step112099⟩, True.intro⟩, step112100⟩, True.intro⟩, True.intro⟩, step112101⟩, True.intro⟩, True.intro⟩, step112102⟩, step112103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112104 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step112105 : Forces 17 181 16 [1,3,15,0,10,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step141731 : Forces 17 181 17 [1,3,0,15,10,0,9,0,14,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141732 : Forces 17 181 17 [1,3,16,15,10,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141733 : Forces 17 181 17 [1,3,0,15,10,16,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step141734 : Forces 17 181 17 [1,3,0,15,10,0,9,16,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step164944 : Forces 17 181 18 [1,3,0,15,10,0,9,0,14,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step164945 : Forces 17 181 18 [1,3,17,15,10,0,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step164946 : Forces 17 181 18 [1,3,0,15,10,17,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step164947 : Forces 17 181 18 [1,3,0,15,10,0,9,17,14,8,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831439882c518828c2)] ?_
  decide +kernel

theorem step164948 : Forces 17 181 18 [1,3,0,15,10,0,9,0,14,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141735 : Forces 17 181 17 [1,3,0,15,10,0,9,0,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164945⟩, True.intro⟩, True.intro⟩, step164946⟩, True.intro⟩, step164947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141736 : Forces 17 181 17 [1,3,0,15,10,0,9,0,14,8,12,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112106 : Forces 17 181 16 [1,3,0,15,10,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141732⟩, True.intro⟩, True.intro⟩, step141733⟩, True.intro⟩, step141734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141735⟩, step141736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112107 : Forces 17 181 16 [1,3,0,0,10,15,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step141737 : Forces 17 181 17 [1,3,0,0,10,0,9,15,14,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step141738 : Forces 17 181 17 [1,3,16,0,10,0,9,15,14,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141739 : Forces 17 181 17 [1,3,0,16,10,0,9,15,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step141740 : Forces 17 181 17 [1,3,0,0,10,16,9,15,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x430a0c5906287312318818c3913c718838c2),(416,p 0x3ac98c58b1c318818c2),(834,p 0xe98c60b1c318818c2)] ?_
  decide +kernel

theorem step164949 : Forces 17 181 18 [1,3,0,0,10,0,9,15,14,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164950 : Forces 17 181 18 [1,3,17,0,10,0,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174855 : Forces 17 181 19 [1,3,0,17,10,0,9,15,14,8,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step174856 : Forces 17 181 19 [1,3,18,17,10,0,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174857 : Forces 17 181 19 [1,3,0,17,10,18,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step174858 : Forces 17 181 19 [1,3,0,17,10,0,9,15,14,8,12,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164951 : Forces 17 181 18 [1,3,0,17,10,0,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174856⟩, True.intro⟩, True.intro⟩, step174857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164952 : Forces 17 181 18 [1,3,0,0,10,17,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step164953 : Forces 17 181 18 [1,3,0,0,10,0,9,15,14,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141741 : Forces 17 181 17 [1,3,0,0,10,0,9,15,14,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164950⟩, step164951⟩, True.intro⟩, step164952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141742 : Forces 17 181 17 [1,3,0,0,10,0,9,15,14,8,12,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step112108 : Forces 17 181 16 [1,3,0,0,10,0,9,15,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141738⟩, step141739⟩, True.intro⟩, step141740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141741⟩, step141742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141743 : Forces 17 181 17 [1,3,0,0,10,0,9,0,14,8,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141744 : Forces 17 181 17 [1,3,16,0,10,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step164954 : Forces 17 181 18 [1,3,0,16,10,0,9,0,14,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step164955 : Forces 17 181 18 [1,3,17,16,10,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164956 : Forces 17 181 18 [1,3,0,16,10,17,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step164957 : Forces 17 181 18 [1,3,0,16,10,0,9,17,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164958 : Forces 17 181 18 [1,3,0,16,10,0,9,0,14,8,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step141745 : Forces 17 181 17 [1,3,0,16,10,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164955⟩, True.intro⟩, True.intro⟩, step164956⟩, True.intro⟩, step164957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141746 : Forces 17 181 17 [1,3,0,0,10,16,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164959 : Forces 17 181 18 [1,3,0,0,10,0,9,16,14,8,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164960 : Forces 17 181 18 [1,3,17,0,10,0,9,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step164961 : Forces 17 181 18 [1,3,0,17,10,0,9,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step164962 : Forces 17 181 18 [1,3,0,0,10,17,9,16,14,8,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step164963 : Forces 17 181 18 [1,3,0,0,10,0,9,16,14,8,12,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141747 : Forces 17 181 17 [1,3,0,0,10,0,9,16,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164960⟩, step164961⟩, True.intro⟩, step164962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141748 : Forces 17 181 17 [1,3,0,0,10,0,9,0,14,8,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112109 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141744⟩, step141745⟩, True.intro⟩, step141746⟩, True.intro⟩, step141747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112110 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,12,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89647 : Forces 17 181 15 [1,3,0,0,10,0,9,0,14,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112105⟩, step112106⟩, True.intro⟩, step112107⟩, True.intro⟩, step112108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112109⟩, step112110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112111 : Forces 17 181 16 [1,3,0,0,10,0,9,0,0,8,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step112112 : Forces 17 181 16 [1,3,15,0,10,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step112113 : Forces 17 181 16 [1,3,0,15,10,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(667,p 0x10a0d60d6accae520e44831439882c518828c2),(222,p 0x6b5a55121071e318a1c318818c2)] ?_
  decide +kernel

theorem step112114 : Forces 17 181 16 [1,3,0,0,10,15,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step141749 : Forces 17 181 17 [1,3,0,0,10,0,9,15,0,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141750 : Forces 17 181 17 [1,3,16,0,10,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141751 : Forces 17 181 17 [1,3,0,16,10,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141752 : Forces 17 181 17 [1,3,0,0,10,16,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step141753 : Forces 17 181 17 [1,3,0,0,10,0,9,15,16,8,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141754 : Forces 17 181 17 [1,3,0,0,10,0,9,15,0,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49ca92628f34618830c2),(4,p 0xc96940b49ca90628f34618830c2),(12,p 0xc96940a49c990628f34518828c2),(8,p 0xb94940949c88e628b24418820c2),(4,p 0xa4a478c62891c318818c2),(2,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step112115 : Forces 17 181 16 [1,3,0,0,10,0,9,15,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141750⟩, step141751⟩, True.intro⟩, step141752⟩, True.intro⟩, True.intro⟩, step141753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141755 : Forces 17 181 17 [1,3,0,0,10,0,9,0,15,8,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141756 : Forces 17 181 17 [1,3,16,0,10,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step141757 : Forces 17 181 17 [1,3,0,16,10,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141758 : Forces 17 181 17 [1,3,0,0,10,16,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164964 : Forces 17 181 18 [1,3,0,0,10,0,9,16,15,8,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164965 : Forces 17 181 18 [1,3,17,0,10,0,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step174859 : Forces 17 181 19 [1,3,0,17,10,0,9,16,15,8,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step174860 : Forces 17 181 19 [1,3,18,17,10,0,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 49 ?_
  decide +kernel

theorem step174861 : Forces 17 181 19 [1,3,0,17,10,18,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step174862 : Forces 17 181 19 [1,3,0,17,10,0,9,16,15,8,12,14,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164966 : Forces 17 181 18 [1,3,0,17,10,0,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174860⟩, True.intro⟩, True.intro⟩, step174861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164967 : Forces 17 181 18 [1,3,0,0,10,17,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step164968 : Forces 17 181 18 [1,3,0,0,10,0,9,16,15,8,12,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141759 : Forces 17 181 17 [1,3,0,0,10,0,9,16,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164965⟩, step164966⟩, True.intro⟩, step164967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141760 : Forces 17 181 17 [1,3,0,0,10,0,9,0,15,8,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step112116 : Forces 17 181 16 [1,3,0,0,10,0,9,0,15,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141756⟩, step141757⟩, True.intro⟩, step141758⟩, True.intro⟩, step141759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112117 : Forces 17 181 16 [1,3,0,0,10,0,9,0,0,8,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89648 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112112⟩, step112113⟩, True.intro⟩, step112114⟩, True.intro⟩, step112115⟩, step112116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89649 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71584 : Forces 17 181 14 [1,3,0,0,10,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89643⟩, step89644⟩, True.intro⟩, step89645⟩, True.intro⟩, step89646⟩, step89647⟩, True.intro⟩, True.intro⟩, step89648⟩, step89649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53294 : Forces 17 181 13 [1,3,0,0,10,0,9,0,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71584
  decide +kernel

end Pure17L181
