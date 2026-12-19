import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89090 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,12,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41c520c4cf34618830c2),(4,p 0x86184d5a862d25cb41c520c44f34618830c2),(12,p 0x86174d5a862d25ca41c4a0c44f34518828c2),(8,p 0x85b64c5a85ad254941c420c3cb24418820c2),(4,p 0x1b6592d6a22420e3491c318818c2),(2,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89091 : Forces 17 181 15 [1,3,14,0,0,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad62108162108)] ?_
  decide +kernel

theorem step89092 : Forces 17 181 15 [1,3,0,14,0,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step110865 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,12,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110866 : Forces 17 181 16 [1,3,15,0,14,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110867 : Forces 17 181 16 [1,3,0,15,14,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step110868 : Forces 17 181 16 [1,3,0,0,14,10,9,15,8,12,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step139973 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,15,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step139974 : Forces 17 181 17 [1,3,16,0,14,10,9,0,8,12,15,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139975 : Forces 17 181 17 [1,3,0,16,14,10,9,0,8,12,15,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2174c62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step139976 : Forces 17 181 17 [1,3,0,0,14,10,9,16,8,12,15,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step163505 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,12,15,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163506 : Forces 17 181 18 [1,3,17,0,14,10,9,0,8,12,15,16,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163507 : Forces 17 181 18 [1,3,0,17,14,10,9,0,8,12,15,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 31 ?_
  decide +kernel

theorem step163508 : Forces 17 181 18 [1,3,0,0,14,10,9,17,8,12,15,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd58f2c518828c2)] ?_
  decide +kernel

theorem step163509 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,12,15,16,17,6,5,2] [] Required := by
  refine collision 4 7 11 13 33 ?_
  decide +kernel

theorem step139977 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163506⟩, step163507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139978 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,15,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110869 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,12,15,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139974⟩, step139975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139977⟩, step139978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139979 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139980 : Forces 17 181 17 [1,3,16,0,14,10,9,0,8,12,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139981 : Forces 17 181 17 [1,3,0,16,14,10,9,0,8,12,0,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step139982 : Forces 17 181 17 [1,3,0,0,14,10,9,16,8,12,0,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step163510 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,12,16,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163511 : Forces 17 181 18 [1,3,17,0,14,10,9,0,8,12,16,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163512 : Forces 17 181 18 [1,3,0,17,14,10,9,0,8,12,16,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 31 ?_
  decide +kernel

theorem step163513 : Forces 17 181 18 [1,3,0,0,14,10,9,17,8,12,16,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step163514 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,12,16,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step139983 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163511⟩, step163512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139984 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,12,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d43169325a0e290612828f34618830c2),(51,p 0x426ad431692e5a0e290610828f34618830c2),(100,p 0x3e62d431692e5a0e250610828f34518828c2),(244,p 0x3a62d431692e520e250610828f34518828c2),(99,p 0x3a62d431692e520e250610828f2c518828c2),(300,p 0x19316a16b495250710830d24418820c2),(191,p 0x64b5a8990838b24318818c2),(4,p 0x64b5a8990838b1c318818c2),(4,p 0x64b5a8890838b1c318818c2),(144,p 0x64b5a889083891c318818c2),(78,p 0x2d6b1084091c318818c2),(27,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step110870 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,12,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139980⟩, step139981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139982⟩, True.intro⟩, True.intro⟩, step139983⟩, True.intro⟩, step139984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110871 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,12,0,0,15,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x192d6b1084091c318818c2),(6667,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step89093 : Forces 17 181 15 [1,3,0,0,14,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110866⟩, step110867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110868⟩, True.intro⟩, True.intro⟩, step110869⟩, step110870⟩, step110871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89094 : Forces 17 181 15 [1,3,0,0,0,10,9,14,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x21861416a18b48c5a05ace4cf34618830c2),(51,p 0x21861356a18b48b5a05ace44f34618830c2),(100,p 0x2185f316a18b48b5a05ace44f34518828c2),(244,p 0x10c2e98b50c5a45ad044f34518828c2),(99,p 0x10c2e98b50c5a45ad044f2c518828c2),(300,p 0x85d64c5a85ad23cd24418820c2),(3,p 0x42cb25ad434b24318818c2),(8,p 0x3ecb25ad434b24318818c2),(180,p 0x3acb25ad434b24318818c2),(8,p 0x3acb25ad434b1c318818c2),(4,p 0x3acb25ad43491c318818c2),(140,p 0x36cb25ad43491c318818c2),(78,p 0xdb25ad62c91c318818c2),(27,p 0x64b5ac59218c6)] ?_
  decide +kernel

theorem step110872 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step110873 : Forces 17 181 16 [1,3,15,0,0,10,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110874 : Forces 17 181 16 [1,3,0,15,0,10,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a2a4a0e21061e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step110875 : Forces 17 181 16 [1,3,0,0,15,10,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step110876 : Forces 17 181 16 [1,3,0,0,0,10,9,15,8,12,14,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step139985 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,12,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139986 : Forces 17 181 17 [1,3,16,0,0,10,9,0,8,12,14,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139987 : Forces 17 181 17 [1,3,0,16,0,10,9,0,8,12,14,15,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step139988 : Forces 17 181 17 [1,3,0,0,16,10,9,0,8,12,14,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step139989 : Forces 17 181 17 [1,3,0,0,0,10,9,16,8,12,14,15,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x4283583cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step139990 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,12,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110877 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139986⟩, step139987⟩, step139988⟩, True.intro⟩, True.intro⟩, step139989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110878 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,14,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step89095 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110873⟩, step110874⟩, step110875⟩, True.intro⟩, True.intro⟩, step110876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110877⟩, step110878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110879 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110880 : Forces 17 181 16 [1,3,15,0,0,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110881 : Forces 17 181 16 [1,3,0,15,0,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d42d692a4a0e21061e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step139991 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,12,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139992 : Forces 17 181 17 [1,3,16,0,15,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139993 : Forces 17 181 17 [1,3,0,16,15,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step139994 : Forces 17 181 17 [1,3,0,0,15,10,9,16,8,12,0,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step163515 : Forces 17 181 18 [1,3,0,0,15,10,9,0,8,12,16,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163516 : Forces 17 181 18 [1,3,17,0,15,10,9,0,8,12,16,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163517 : Forces 17 181 18 [1,3,0,17,15,10,9,0,8,12,16,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163518 : Forces 17 181 18 [1,3,0,0,15,10,9,17,8,12,16,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step163519 : Forces 17 181 18 [1,3,0,0,15,10,9,0,8,12,16,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step139995 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,12,16,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163516⟩, step163517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139996 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,12,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x4282d4316932620e2d0614829344718838c2),(46,p 0x4282d4316932620e29061282913c618830c2),(2,p 0x427ad43169325a0e29061282913c618830c2),(78,p 0x426ad431692e5a0e290610828f34618830c2),(321,p 0x4262d431692e520e250610828f34518828c2),(379,p 0x19316a16b495250710830d2c418820c2),(81,p 0x19316a16b495250710830b24418820c2),(308,p 0xc96b50b5a4a90838b1c318818c2),(14,p 0xb5ac89083891c318818c2),(43,p 0x2d6b1084091c318818c2),(964,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step110882 : Forces 17 181 16 [1,3,0,0,15,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139992⟩, step139993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139994⟩, True.intro⟩, True.intro⟩, step139995⟩, True.intro⟩, step139996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110883 : Forces 17 181 16 [1,3,0,0,0,10,9,15,8,12,0,14,0,6,5,2] [] Required := by
  refine priced 10001 [(769,p 0x8506b0d98b50c5a45ad044d2c418820c2),(385,p 0x42835864c5a85ad244d2c418820c2),(1923,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step139997 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,12,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139998 : Forces 17 181 17 [1,3,16,0,0,10,9,0,8,12,15,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139999 : Forces 17 181 17 [1,3,0,16,0,10,9,0,8,12,15,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step140000 : Forces 17 181 17 [1,3,0,0,16,10,9,0,8,12,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step140001 : Forces 17 181 17 [1,3,0,0,0,10,9,16,8,12,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step140002 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,12,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110884 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139998⟩, step139999⟩, step140000⟩, True.intro⟩, True.intro⟩, step140001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110885 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,12,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89096 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110880⟩, step110881⟩, step110882⟩, True.intro⟩, True.intro⟩, step110883⟩, True.intro⟩, True.intro⟩, step110884⟩, True.intro⟩, step110885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89097 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,12,0,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71515 : Forces 17 181 14 [1,3,0,0,0,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89091⟩, step89092⟩, step89093⟩, True.intro⟩, True.intro⟩, step89094⟩, True.intro⟩, True.intro⟩, step89095⟩, step89096⟩, step89097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53068 : Forces 17 181 13 [1,3,0,0,0,10,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71515
  decide +kernel

theorem step89098 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,0,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step89099 : Forces 17 181 15 [1,3,14,0,0,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step110886 : Forces 17 181 16 [1,3,0,14,0,10,9,0,8,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110887 : Forces 17 181 16 [1,3,15,14,0,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110888 : Forces 17 181 16 [1,3,0,14,15,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10c2731664c524b948389418420a2c518828c2),(666,p 0x85b318b2e5a924c941c420c24418820c2),(1334,p 0xc6305294)] ?_
  decide +kernel

theorem step110889 : Forces 17 181 16 [1,3,0,14,0,10,9,15,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(190,p 0x2185062cd98a48c5205a8e294626414834618830c2),(191,p 0x2185062cc98a48b5205a8e294626394834618830c2),(857,p 0x85d318b325a9229481e314824418820c2),(95,p 0xdb263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step140003 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,15,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140004 : Forces 17 181 17 [1,3,16,14,0,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step140005 : Forces 17 181 17 [1,3,0,14,16,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step140006 : Forces 17 181 17 [1,3,0,14,0,10,9,16,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step163520 : Forces 17 181 18 [1,3,0,14,0,10,9,0,8,15,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163521 : Forces 17 181 18 [1,3,17,14,0,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step163522 : Forces 17 181 18 [1,3,0,14,17,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step163523 : Forces 17 181 18 [1,3,0,14,0,10,9,17,8,15,12,16,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8506b0835635aa26394834618830c2),(416,p 0x2139ac1e314824418820c2),(417,p 0x2135ac1e314824418820c2)] ?_
  decide +kernel

theorem step163524 : Forces 17 181 18 [1,3,0,14,0,10,9,0,8,15,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step140007 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163521⟩, True.intro⟩, step163522⟩, True.intro⟩, True.intro⟩, step163523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140008 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,15,12,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110890 : Forces 17 181 16 [1,3,0,14,0,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140004⟩, True.intro⟩, step140005⟩, True.intro⟩, True.intro⟩, step140006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140007⟩, step140008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140009 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,0,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140010 : Forces 17 181 17 [1,3,16,14,0,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163525 : Forces 17 181 18 [1,3,0,14,16,10,9,0,8,0,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163526 : Forces 17 181 18 [1,3,17,14,16,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step163527 : Forces 17 181 18 [1,3,0,14,16,10,9,17,8,0,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step174293 : Forces 17 181 19 [1,3,0,14,16,10,9,0,8,17,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174294 : Forces 17 181 19 [1,3,18,14,16,10,9,0,8,17,12,15,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 52 ?_
  decide +kernel

theorem step174295 : Forces 17 181 19 [1,3,0,14,16,10,9,18,8,17,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174296 : Forces 17 181 19 [1,3,0,14,16,10,9,0,8,17,12,15,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163528 : Forces 17 181 18 [1,3,0,14,16,10,9,0,8,17,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163529 : Forces 17 181 18 [1,3,0,14,16,10,9,0,8,0,12,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140011 : Forces 17 181 17 [1,3,0,14,16,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163527⟩, True.intro⟩, step163528⟩, True.intro⟩, True.intro⟩, step163529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140012 : Forces 17 181 17 [1,3,0,14,0,10,9,16,8,0,12,15,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step163530 : Forces 17 181 18 [1,3,0,14,0,10,9,0,8,16,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163531 : Forces 17 181 18 [1,3,17,14,0,10,9,0,8,16,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163532 : Forces 17 181 18 [1,3,0,14,17,10,9,0,8,16,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step163533 : Forces 17 181 18 [1,3,0,14,0,10,9,17,8,16,12,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step163534 : Forces 17 181 18 [1,3,0,14,0,10,9,0,8,16,12,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step140013 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163531⟩, True.intro⟩, step163532⟩, True.intro⟩, True.intro⟩, step163533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140014 : Forces 17 181 17 [1,3,0,14,0,10,9,0,8,0,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110891 : Forces 17 181 16 [1,3,0,14,0,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140010⟩, True.intro⟩, step140011⟩, True.intro⟩, True.intro⟩, step140012⟩, True.intro⟩, step140013⟩, True.intro⟩, True.intro⟩, step140014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110892 : Forces 17 181 16 [1,3,0,14,0,10,9,0,8,0,12,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89100 : Forces 17 181 15 [1,3,0,14,0,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110887⟩, True.intro⟩, step110888⟩, True.intro⟩, True.intro⟩, step110889⟩, True.intro⟩, step110890⟩, True.intro⟩, step110891⟩, step110892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110893 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110894 : Forces 17 181 16 [1,3,15,0,14,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110895 : Forces 17 181 16 [1,3,0,15,14,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10c283166cc524b96838a4184a0a34618830c2),(555,p 0x85b318b2e5a924c941c420c24418820c2),(1111,p 0xc6305294)] ?_
  decide +kernel

theorem step110896 : Forces 17 181 16 [1,3,0,0,14,10,9,15,8,0,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step140015 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,15,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140016 : Forces 17 181 17 [1,3,16,0,14,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163535 : Forces 17 181 18 [1,3,0,16,14,10,9,0,8,15,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163536 : Forces 17 181 18 [1,3,17,16,14,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 33 ?_
  decide +kernel

theorem step163537 : Forces 17 181 18 [1,3,0,16,14,10,9,17,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step174297 : Forces 17 181 19 [1,3,0,16,14,10,9,0,8,15,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174298 : Forces 17 181 19 [1,3,18,16,14,10,9,0,8,15,12,17,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 52 ?_
  decide +kernel

theorem step174299 : Forces 17 181 19 [1,3,0,16,14,10,9,18,8,15,12,17,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step174300 : Forces 17 181 19 [1,3,0,16,14,10,9,0,8,15,12,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step163538 : Forces 17 181 18 [1,3,0,16,14,10,9,0,8,15,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163539 : Forces 17 181 18 [1,3,0,16,14,10,9,0,8,15,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140017 : Forces 17 181 17 [1,3,0,16,14,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163538⟩, step163539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140018 : Forces 17 181 17 [1,3,0,0,14,10,9,16,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step163540 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,15,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163541 : Forces 17 181 18 [1,3,17,0,14,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174301 : Forces 17 181 19 [1,3,0,17,14,10,9,0,8,15,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174302 : Forces 17 181 19 [1,3,18,17,14,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step174303 : Forces 17 181 19 [1,3,0,17,14,10,9,18,8,15,12,16,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step174304 : Forces 17 181 19 [1,3,0,17,14,10,9,0,8,15,12,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163542 : Forces 17 181 18 [1,3,0,17,14,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163543 : Forces 17 181 18 [1,3,0,0,14,10,9,17,8,15,12,16,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1cd58f2c518828c2),(834,p 0x1cd68b1c318818c2)] ?_
  decide +kernel

theorem step163544 : Forces 17 181 18 [1,3,0,0,14,10,9,0,8,15,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step140019 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,15,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163541⟩, step163542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140020 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,15,12,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110897 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140016⟩, step140017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140019⟩, step140020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140021 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,0,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140022 : Forces 17 181 17 [1,3,16,0,14,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step140023 : Forces 17 181 17 [1,3,0,16,14,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x8506b0835664c524b96838a4184a0a34618830c2),(416,p 0x8506b0835664c524b9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step140024 : Forces 17 181 17 [1,3,0,0,14,10,9,16,8,0,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step140025 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,16,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step140026 : Forces 17 181 17 [1,3,0,0,14,10,9,0,8,0,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110898 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140022⟩, step140023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140024⟩, True.intro⟩, step140025⟩, True.intro⟩, True.intro⟩, step140026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110899 : Forces 17 181 16 [1,3,0,0,14,10,9,0,8,0,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step89101 : Forces 17 181 15 [1,3,0,0,14,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110894⟩, step110895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110896⟩, True.intro⟩, step110897⟩, True.intro⟩, step110898⟩, step110899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89102 : Forces 17 181 15 [1,3,0,0,0,10,9,14,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(541,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(180,p 0x10ba631664b52452903cd24418820c2),(180,p 0x10b6631664b52452903cb24418820c2),(180,p 0x85b318b2e5a923cb24418820c2),(90,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step110900 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,14,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step110901 : Forces 17 181 16 [1,3,15,0,0,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step140027 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,14,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140028 : Forces 17 181 17 [1,3,16,15,0,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step140029 : Forces 17 181 17 [1,3,0,15,16,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140030 : Forces 17 181 17 [1,3,0,15,0,10,9,16,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a1e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step163545 : Forces 17 181 18 [1,3,0,15,0,10,9,0,8,14,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163546 : Forces 17 181 18 [1,3,17,15,0,10,9,0,8,14,12,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163547 : Forces 17 181 18 [1,3,0,15,17,10,9,0,8,14,12,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163548 : Forces 17 181 18 [1,3,0,15,0,10,9,17,8,14,12,16,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step163549 : Forces 17 181 18 [1,3,0,15,0,10,9,0,8,14,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step140031 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,14,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163546⟩, True.intro⟩, step163547⟩, True.intro⟩, True.intro⟩, step163548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140032 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,14,12,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110902 : Forces 17 181 16 [1,3,0,15,0,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140028⟩, True.intro⟩, step140029⟩, True.intro⟩, True.intro⟩, step140030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140031⟩, step140032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110903 : Forces 17 181 16 [1,3,0,0,15,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step110904 : Forces 17 181 16 [1,3,0,0,0,10,9,15,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step140033 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,14,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step140034 : Forces 17 181 17 [1,3,16,0,0,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163550 : Forces 17 181 18 [1,3,0,16,0,10,9,0,8,14,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163551 : Forces 17 181 18 [1,3,17,16,0,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163552 : Forces 17 181 18 [1,3,0,16,17,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step163553 : Forces 17 181 18 [1,3,0,16,0,10,9,17,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step163554 : Forces 17 181 18 [1,3,0,16,0,10,9,0,8,14,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step140035 : Forces 17 181 17 [1,3,0,16,0,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163551⟩, True.intro⟩, step163552⟩, True.intro⟩, True.intro⟩, step163553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140036 : Forces 17 181 17 [1,3,0,0,16,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140037 : Forces 17 181 17 [1,3,0,0,0,10,9,16,8,14,12,15,0,6,5,2] [] Required := by
  refine priced 10001 [(444,p 0x10a0d6106ac6b544cf34618830c2),(334,p 0x8506b0735644d24418820c2),(889,p 0x6b5a3491c318818c2)] ?_
  decide +kernel

theorem step140038 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,14,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110905 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140034⟩, step140035⟩, step140036⟩, True.intro⟩, True.intro⟩, step140037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110906 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,14,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step89103 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110901⟩, step110902⟩, step110903⟩, True.intro⟩, True.intro⟩, step110904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110905⟩, step110906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110907 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,0,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110908 : Forces 17 181 16 [1,3,15,0,0,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step140039 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,0,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140040 : Forces 17 181 17 [1,3,16,15,0,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step140041 : Forces 17 181 17 [1,3,0,15,16,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step140042 : Forces 17 181 17 [1,3,0,15,0,10,9,16,8,0,12,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step163555 : Forces 17 181 18 [1,3,0,15,0,10,9,0,8,16,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163556 : Forces 17 181 18 [1,3,17,15,0,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step163557 : Forces 17 181 18 [1,3,0,15,17,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163558 : Forces 17 181 18 [1,3,0,15,0,10,9,17,8,16,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163559 : Forces 17 181 18 [1,3,0,15,0,10,9,0,8,16,12,14,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step140043 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163556⟩, True.intro⟩, step163557⟩, True.intro⟩, True.intro⟩, step163558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140044 : Forces 17 181 17 [1,3,0,15,0,10,9,0,8,0,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110909 : Forces 17 181 16 [1,3,0,15,0,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140040⟩, True.intro⟩, step140041⟩, True.intro⟩, True.intro⟩, step140042⟩, True.intro⟩, step140043⟩, True.intro⟩, True.intro⟩, step140044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140045 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,0,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140046 : Forces 17 181 17 [1,3,16,0,15,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163560 : Forces 17 181 18 [1,3,0,16,15,10,9,0,8,0,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163561 : Forces 17 181 18 [1,3,17,16,15,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b07b5664c524b948389418420a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step163562 : Forces 17 181 18 [1,3,0,16,15,10,9,17,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163563 : Forces 17 181 18 [1,3,0,16,15,10,9,0,8,17,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step163564 : Forces 17 181 18 [1,3,0,16,15,10,9,0,8,0,12,14,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step140047 : Forces 17 181 17 [1,3,0,16,15,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163562⟩, True.intro⟩, step163563⟩, True.intro⟩, True.intro⟩, step163564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140048 : Forces 17 181 17 [1,3,0,0,15,10,9,16,8,0,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step163565 : Forces 17 181 18 [1,3,0,0,15,10,9,0,8,16,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163566 : Forces 17 181 18 [1,3,17,0,15,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step163567 : Forces 17 181 18 [1,3,0,17,15,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163568 : Forces 17 181 18 [1,3,0,0,15,10,9,17,8,16,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163569 : Forces 17 181 18 [1,3,0,0,15,10,9,0,8,16,12,14,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step140049 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,16,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163566⟩, step163567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140050 : Forces 17 181 17 [1,3,0,0,15,10,9,0,8,0,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step110910 : Forces 17 181 16 [1,3,0,0,15,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140046⟩, step140047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140048⟩, True.intro⟩, step140049⟩, True.intro⟩, True.intro⟩, step140050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110911 : Forces 17 181 16 [1,3,0,0,0,10,9,15,8,0,12,14,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2141ac20d59b314918a40b51c528c4d134618830c2),(741,p 0x42735864b52452903cd24418820c2),(370,p 0x39ad2a52923491c318818c2)] ?_
  decide +kernel

theorem step140051 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,15,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step140052 : Forces 17 181 17 [1,3,16,0,0,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163570 : Forces 17 181 18 [1,3,0,16,0,10,9,0,8,15,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163571 : Forces 17 181 18 [1,3,17,16,0,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163572 : Forces 17 181 18 [1,3,0,16,17,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step163573 : Forces 17 181 18 [1,3,0,16,0,10,9,17,8,15,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163574 : Forces 17 181 18 [1,3,0,16,0,10,9,0,8,15,12,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step140053 : Forces 17 181 17 [1,3,0,16,0,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163571⟩, True.intro⟩, step163572⟩, True.intro⟩, True.intro⟩, step163573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140054 : Forces 17 181 17 [1,3,0,0,16,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step140055 : Forces 17 181 17 [1,3,0,0,0,10,9,16,8,15,12,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step140056 : Forces 17 181 17 [1,3,0,0,0,10,9,0,8,15,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110912 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140052⟩, step140053⟩, step140054⟩, True.intro⟩, True.intro⟩, step140055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110913 : Forces 17 181 16 [1,3,0,0,0,10,9,0,8,0,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89104 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110908⟩, step110909⟩, step110910⟩, True.intro⟩, True.intro⟩, step110911⟩, True.intro⟩, step110912⟩, True.intro⟩, True.intro⟩, step110913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89105 : Forces 17 181 15 [1,3,0,0,0,10,9,0,8,0,12,0,14,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x21398b325a9254941c4a0c3cd24418820c2),(342,p 0x1d318b2e5a9254941c4a0c3cd24418820c2),(1196,p 0xd98c5972d4926420e34b1c318818c2),(428,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step71516 : Forces 17 181 14 [1,3,0,0,0,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89099⟩, step89100⟩, step89101⟩, True.intro⟩, True.intro⟩, step89102⟩, True.intro⟩, step89103⟩, True.intro⟩, step89104⟩, step89105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53069 : Forces 17 181 13 [1,3,0,0,0,10,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71516
  decide +kernel

end Pure17L181
