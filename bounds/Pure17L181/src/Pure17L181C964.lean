import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52703 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931281693954cf34618830c2),(4,p 0x10c309ab5192d2816939544f34618830c2),(12,p 0x10c2e9ab5192d2814939344f34518828c2),(8,p 0x10b6c98b51729281293913cb24418820c2),(4,p 0x1b6592d6a14948f3491c318818c2),(2,p 0x6d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step52704 : Forces 17 181 13 [1,3,12,0,0,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad62529162108)] ?_
  decide +kernel

theorem step52705 : Forces 17 181 13 [1,3,0,12,0,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x8616cc5a8b96940a49c9a239482c518828c2),(209,p 0x85f64c5a8b94940949c89e314824418820c2),(208,p 0x85b64c5a8b94940949c89a294824418820c2),(417,p 0x64b5ac318c),(833,p 0x325ad6),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step88234 : Forces 17 181 15 [1,3,0,0,12,0,8,10,0,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88235 : Forces 17 181 15 [1,3,14,0,12,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step88236 : Forces 17 181 15 [1,3,0,14,12,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x430ba6ad464b4a05a4e4c831439882c518828c2),(278,p 0x430b662d45cb4a0524e4c831439882c518828c2),(277,p 0x430b262d45cb4a0524e4c831439882c518828c2),(278,p 0x430b262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88237 : Forces 17 181 15 [1,3,0,0,12,14,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(641,p 0x2185b316a2e5a50292712930f2c518828c2),(513,p 0x10bac98b517292814938d24418820c2),(128,p 0x85b64b5a8a92940b1c318818c2),(256,p 0x1d6572d6a1294891c318818c2),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step88238 : Forces 17 181 15 [1,3,0,0,12,0,8,10,14,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(252,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(440,p 0x430ba62d4316916b40b59c990628f2c518828c2),(251,p 0x2185b316a18b48b5a0990628f2c518828c2),(63,p 0x85d64b5a888e628b1c318818c2),(126,p 0x6d964b5a878c62891c318818c2),(315,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step109164 : Forces 17 181 16 [1,3,0,0,12,0,8,10,0,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109165 : Forces 17 181 16 [1,3,15,0,12,0,8,10,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step109166 : Forces 17 181 16 [1,3,0,15,12,0,8,10,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(370,p 0x2184d62c63145ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step109167 : Forces 17 181 16 [1,3,0,0,12,15,8,10,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109168 : Forces 17 181 16 [1,3,0,0,12,0,8,10,15,9,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(417,p 0x1f64c62c78c628b1c318818c2),(417,p 0x1b64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step137681 : Forces 17 181 17 [1,3,0,0,12,0,8,10,0,9,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step137682 : Forces 17 181 17 [1,3,16,0,12,0,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step137683 : Forces 17 181 17 [1,3,0,16,12,0,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step161680 : Forces 17 181 18 [1,3,0,0,12,16,8,10,0,9,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step161681 : Forces 17 181 18 [1,3,17,0,12,16,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step161682 : Forces 17 181 18 [1,3,0,17,12,16,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step161683 : Forces 17 181 18 [1,3,0,0,12,16,8,10,17,9,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step161684 : Forces 17 181 18 [1,3,0,0,12,16,8,10,0,9,14,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137684 : Forces 17 181 17 [1,3,0,0,12,16,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161681⟩, step161682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137685 : Forces 17 181 17 [1,3,0,0,12,0,8,10,16,9,14,15,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac1cd58d6a8990628f2c518828c2),(714,p 0x10a0d60d6ac990628f2c518828c2),(477,p 0xe6b478c62891c318818c2)] ?_
  decide +kernel

theorem step137686 : Forces 17 181 17 [1,3,0,0,12,0,8,10,0,9,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step109169 : Forces 17 181 16 [1,3,0,0,12,0,8,10,0,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137682⟩, step137683⟩, True.intro⟩, step137684⟩, True.intro⟩, True.intro⟩, step137685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109170 : Forces 17 181 16 [1,3,0,0,12,0,8,10,0,9,14,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109cc58c628b96940a49c990628f2c518828c2),(834,p 0x63185494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step88239 : Forces 17 181 15 [1,3,0,0,12,0,8,10,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109165⟩, step109166⟩, True.intro⟩, step109167⟩, True.intro⟩, True.intro⟩, step109168⟩, True.intro⟩, True.intro⟩, step109169⟩, step109170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88240 : Forces 17 181 15 [1,3,0,0,12,0,8,10,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a8c96940a49c990628f2c518828c2),(477,p 0x35ad2e5ad425290e63091c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step88241 : Forces 17 181 15 [1,3,0,0,12,0,8,10,0,9,0,0,14,6,5,2] [] Required := by
  refine priced 10001 [(102,p 0x2184e5a8c96940b49ca92629134518828c2),(609,p 0x2174d5a8c96940a49c990628f34518828c2),(101,p 0x2174d5a8c96940a49c990628f2c518828c2),(102,p 0xcb25ad45494a078c628b1c318818c2),(304,p 0xcae5ad45494a078c628b1c318818c2),(102,p 0x32b96b50a4a478c62891c318818c2),(152,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71408 : Forces 17 181 14 [1,3,0,0,12,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88235⟩, step88236⟩, True.intro⟩, step88237⟩, True.intro⟩, True.intro⟩, step88238⟩, True.intro⟩, step88239⟩, step88240⟩, step88241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52706 : Forces 17 181 13 [1,3,0,0,12,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71408
  decide +kernel

theorem step52707 : Forces 17 181 13 [1,3,0,0,0,12,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8616cc5a8b96940a49c4a4c44f2c418820c2),(1,p 0x6d95cb5a84a522c91c318818c2),(1,p 0x192d6b162108)] ?_
  decide +kernel

theorem step52708 : Forces 17 181 13 [1,3,0,0,0,0,8,10,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(145,p 0x86184e5a862d2316816b3955512c518828c2),(145,p 0x430ba62d4316916b4154cf24418820c2),(1304,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step88242 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88243 : Forces 17 181 15 [1,3,14,0,0,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step109171 : Forces 17 181 16 [1,3,0,14,0,0,8,10,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109172 : Forces 17 181 16 [1,3,15,14,0,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step137687 : Forces 17 181 17 [1,3,0,14,15,0,8,10,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137688 : Forces 17 181 17 [1,3,16,14,15,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step161685 : Forces 17 181 18 [1,3,0,14,15,16,8,10,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161686 : Forces 17 181 18 [1,3,17,14,15,16,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161687 : Forces 17 181 18 [1,3,0,14,15,16,8,10,17,9,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step161688 : Forces 17 181 18 [1,3,0,14,15,16,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step161689 : Forces 17 181 18 [1,3,0,14,15,16,8,10,0,9,12,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137689 : Forces 17 181 17 [1,3,0,14,15,16,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161687⟩, True.intro⟩, True.intro⟩, step161688⟩, step161689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137690 : Forces 17 181 17 [1,3,0,14,15,0,8,10,16,9,12,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x4309cc58d62863124c8314398834518828c2),(1,p 0x10b66316318a22398a24418820c2)] ?_
  decide +kernel

theorem step161690 : Forces 17 181 18 [1,3,0,14,15,0,8,10,0,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161691 : Forces 17 181 18 [1,3,17,14,15,0,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step177150 : Forces 17 181 20 [1,3,0,14,15,17,8,10,0,9,12,16,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177151 : Forces 17 181 20 [1,3,19,14,15,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step177152 : Forces 17 181 20 [1,3,0,14,15,17,8,10,19,9,12,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 28 ?_
  decide +kernel

theorem step177153 : Forces 17 181 20 [1,3,0,14,15,17,8,10,0,9,12,16,19,6,5,2] [] Required := by
  refine collision 4 6 12 16 32 ?_
  decide +kernel

theorem step173717 : Forces 17 181 19 [1,3,0,14,15,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161692 : Forces 17 181 18 [1,3,0,14,15,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step173717
  decide +kernel

theorem step161693 : Forces 17 181 18 [1,3,0,14,15,0,8,10,17,9,12,16,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x10a0d60f6ac6b544c831439882c518828c2),(1111,p 0x2135ac22398a24418820c2),(1112,p 0x318c)] ?_
  decide +kernel

theorem step161694 : Forces 17 181 18 [1,3,0,14,15,0,8,10,0,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137691 : Forces 17 181 17 [1,3,0,14,15,0,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161691⟩, True.intro⟩, True.intro⟩, step161692⟩, True.intro⟩, True.intro⟩, step161693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137692 : Forces 17 181 17 [1,3,0,14,15,0,8,10,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109173 : Forces 17 181 16 [1,3,0,14,15,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137688⟩, True.intro⟩, True.intro⟩, step137689⟩, True.intro⟩, True.intro⟩, step137690⟩, True.intro⟩, True.intro⟩, step137691⟩, step137692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137693 : Forces 17 181 17 [1,3,0,14,0,15,8,10,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137694 : Forces 17 181 17 [1,3,16,14,0,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step161695 : Forces 17 181 18 [1,3,0,14,16,15,8,10,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161696 : Forces 17 181 18 [1,3,17,14,16,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161697 : Forces 17 181 18 [1,3,0,14,16,15,8,10,17,9,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step177154 : Forces 17 181 20 [1,3,0,14,16,15,8,10,0,9,12,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177155 : Forces 17 181 20 [1,3,19,14,16,15,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step177156 : Forces 17 181 20 [1,3,0,14,16,15,8,10,19,9,12,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177157 : Forces 17 181 20 [1,3,0,14,16,15,8,10,0,9,12,17,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step173718 : Forces 17 181 19 [1,3,0,14,16,15,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161698 : Forces 17 181 18 [1,3,0,14,16,15,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step173718
  decide +kernel

theorem step161699 : Forces 17 181 18 [1,3,0,14,16,15,8,10,0,9,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137695 : Forces 17 181 17 [1,3,0,14,16,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161697⟩, True.intro⟩, True.intro⟩, step161698⟩, step161699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137696 : Forces 17 181 17 [1,3,0,14,0,15,8,10,16,9,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d628631231882239482c518828c2),(4,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step137697 : Forces 17 181 17 [1,3,0,14,0,15,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step137698 : Forces 17 181 17 [1,3,0,14,0,15,8,10,0,9,12,0,16,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948529418c6)] ?_
  decide +kernel

theorem step109174 : Forces 17 181 16 [1,3,0,14,0,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137694⟩, True.intro⟩, step137695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137696⟩, True.intro⟩, True.intro⟩, step137697⟩, step137698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109175 : Forces 17 181 16 [1,3,0,14,0,0,8,10,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x861358b18c50c6249a239482c518828c2),(666,p 0x42e98c58c62889e314824418820c2)] ?_
  decide +kernel

theorem step109176 : Forces 17 181 16 [1,3,0,14,0,0,8,10,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(834,p 0x6b5a25291e294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step109177 : Forces 17 181 16 [1,3,0,14,0,0,8,10,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88244 : Forces 17 181 15 [1,3,0,14,0,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109172⟩, True.intro⟩, step109173⟩, step109174⟩, True.intro⟩, True.intro⟩, step109175⟩, True.intro⟩, True.intro⟩, step109176⟩, step109177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109178 : Forces 17 181 16 [1,3,0,0,14,0,8,10,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109179 : Forces 17 181 16 [1,3,15,0,14,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step137699 : Forces 17 181 17 [1,3,0,15,14,0,8,10,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137700 : Forces 17 181 17 [1,3,16,15,14,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step161700 : Forces 17 181 18 [1,3,0,15,14,16,8,10,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161701 : Forces 17 181 18 [1,3,17,15,14,16,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161702 : Forces 17 181 18 [1,3,0,15,14,16,8,10,17,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step161703 : Forces 17 181 18 [1,3,0,15,14,16,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step161704 : Forces 17 181 18 [1,3,0,15,14,16,8,10,0,9,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137701 : Forces 17 181 17 [1,3,0,15,14,16,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161702⟩, True.intro⟩, True.intro⟩, step161703⟩, step161704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137702 : Forces 17 181 17 [1,3,0,15,14,0,8,10,16,9,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x4309ec58d628631254831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(741,p 0xc630318c)] ?_
  decide +kernel

theorem step161705 : Forces 17 181 18 [1,3,0,15,14,0,8,10,0,9,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161706 : Forces 17 181 18 [1,3,17,15,14,0,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step177158 : Forces 17 181 20 [1,3,0,15,14,17,8,10,0,9,12,16,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177159 : Forces 17 181 20 [1,3,19,15,14,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 37 ?_
  decide +kernel

theorem step177160 : Forces 17 181 20 [1,3,0,15,14,17,8,10,19,9,12,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 28 ?_
  decide +kernel

theorem step177161 : Forces 17 181 20 [1,3,0,15,14,17,8,10,0,9,12,16,19,6,5,2] [] Required := by
  refine collision 5 7 12 14 25 ?_
  decide +kernel

theorem step173719 : Forces 17 181 19 [1,3,0,15,14,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161707 : Forces 17 181 18 [1,3,0,15,14,17,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step173719
  decide +kernel

theorem step161708 : Forces 17 181 18 [1,3,0,15,14,0,8,10,17,9,12,16,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x10a0d60f6ac6b544c831439882c518828c2),(1111,p 0x2135ac22398a24418820c2),(1112,p 0x318c)] ?_
  decide +kernel

theorem step161709 : Forces 17 181 18 [1,3,0,15,14,0,8,10,0,9,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step137703 : Forces 17 181 17 [1,3,0,15,14,0,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161706⟩, True.intro⟩, True.intro⟩, step161707⟩, True.intro⟩, True.intro⟩, step161708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137704 : Forces 17 181 17 [1,3,0,15,14,0,8,10,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109180 : Forces 17 181 16 [1,3,0,15,14,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137700⟩, True.intro⟩, True.intro⟩, step137701⟩, True.intro⟩, True.intro⟩, step137702⟩, True.intro⟩, True.intro⟩, step137703⟩, step137704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137705 : Forces 17 181 17 [1,3,0,0,14,15,8,10,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step137706 : Forces 17 181 17 [1,3,16,0,14,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step161710 : Forces 17 181 18 [1,3,0,16,14,15,8,10,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161711 : Forces 17 181 18 [1,3,17,16,14,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step161712 : Forces 17 181 18 [1,3,0,16,14,15,8,10,17,9,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step161713 : Forces 17 181 18 [1,3,0,16,14,15,8,10,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step161714 : Forces 17 181 18 [1,3,0,16,14,15,8,10,0,9,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137707 : Forces 17 181 17 [1,3,0,16,14,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161712⟩, True.intro⟩, True.intro⟩, step161713⟩, step161714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137708 : Forces 17 181 17 [1,3,0,0,14,15,8,10,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step137709 : Forces 17 181 17 [1,3,0,0,14,15,8,10,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step137710 : Forces 17 181 17 [1,3,0,0,14,15,8,10,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109181 : Forces 17 181 16 [1,3,0,0,14,15,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137706⟩, step137707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137708⟩, True.intro⟩, True.intro⟩, step137709⟩, step137710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109182 : Forces 17 181 16 [1,3,0,0,14,0,8,10,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(417,p 0x1f64c62c78c628b1c318818c2),(417,p 0x1b64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109183 : Forces 17 181 16 [1,3,0,0,14,0,8,10,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8c96940b49c990628f2c518828c2),(769,p 0x6b5a25290e63091c318818c2),(770,p 0x4a5218c61218c6),(769,p 0x63182108)] ?_
  decide +kernel

theorem step109184 : Forces 17 181 16 [1,3,0,0,14,0,8,10,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88245 : Forces 17 181 15 [1,3,0,0,14,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109179⟩, step109180⟩, True.intro⟩, step109181⟩, True.intro⟩, True.intro⟩, step109182⟩, True.intro⟩, True.intro⟩, step109183⟩, step109184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88246 : Forces 17 181 15 [1,3,0,0,0,14,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58f628c98940b49c524c4d134618830c2),(476,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(477,p 0x6cc6304a522c91c318818c2),(476,p 0x162108)] ?_
  decide +kernel

theorem step88247 : Forces 17 181 15 [1,3,0,0,0,0,8,10,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x2185062c6b14318918c4154cf34618830c2),(1,p 0x10c27316358a18c49344f34518828c2),(2,p 0x85b318b18c5113cb24418820c2)] ?_
  decide +kernel

theorem step88248 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x4283583dab1ad5192d2816939344f2c518828c2),(555,p 0x109ad61729281293913cb24418820c2),(556,p 0x35ad12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step88249 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x318c12948d2c91c318818c2),(6667,p 0x18c6094a46962108)] ?_
  decide +kernel

theorem step71409 : Forces 17 181 14 [1,3,0,0,0,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88243⟩, step88244⟩, step88245⟩, step88246⟩, True.intro⟩, True.intro⟩, step88247⟩, True.intro⟩, True.intro⟩, step88248⟩, step88249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52709 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71409
  decide +kernel

theorem step88250 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88251 : Forces 17 181 15 [1,3,14,0,0,0,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step88252 : Forces 17 181 15 [1,3,0,14,0,0,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835874d5a8c96940a49c9a239482c518828c2),(357,p 0x42735864c5a8a94940949c89e294824418820c2),(1072,p 0xb5ac4a5234529418c6),(357,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step88253 : Forces 17 181 15 [1,3,0,0,14,0,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a8c96940a49c990628f2c518828c2),(477,p 0x35ad2e5ad425290e63091c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step109185 : Forces 17 181 16 [1,3,0,0,0,14,8,10,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109186 : Forces 17 181 16 [1,3,15,0,0,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step109187 : Forces 17 181 16 [1,3,0,15,0,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x109ed619316a2e525029271e314824418820c2),(769,p 0x109cd619316a2a525025271e294824418820c2),(770,p 0x2d6b12948529418c6),(2307,p 0xb5ac294a)] ?_
  decide +kernel

theorem step137711 : Forces 17 181 17 [1,3,0,0,15,14,8,10,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step137712 : Forces 17 181 17 [1,3,16,0,15,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step137713 : Forces 17 181 17 [1,3,0,16,15,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137714 : Forces 17 181 17 [1,3,0,0,15,14,8,10,16,9,0,12,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x8506b10a0b50d5a462d0316716b3113c718838c2),(4,p 0x10a0d619316a16b48d24418820c2),(1,p 0xd6b4b96b5091c318818c2),(8,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step137715 : Forces 17 181 17 [1,3,0,0,15,14,8,10,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step137716 : Forces 17 181 17 [1,3,0,0,15,14,8,10,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109188 : Forces 17 181 16 [1,3,0,0,15,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137712⟩, step137713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137714⟩, True.intro⟩, step137715⟩, True.intro⟩, step137716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109189 : Forces 17 181 16 [1,3,0,0,0,14,8,10,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(645,p 0x42835864c5a85ad23cd24418820c2),(322,p 0xd6b462d63491c318818c2),(1291,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step137717 : Forces 17 181 17 [1,3,0,0,0,14,8,10,0,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step137718 : Forces 17 181 17 [1,3,16,0,0,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step137719 : Forces 17 181 17 [1,3,0,16,0,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step161715 : Forces 17 181 18 [1,3,0,0,16,14,8,10,0,9,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step161716 : Forces 17 181 18 [1,3,17,0,16,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177162 : Forces 17 181 20 [1,3,0,17,16,14,8,10,0,9,15,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177163 : Forces 17 181 20 [1,3,19,17,16,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 36 ?_
  decide +kernel

theorem step177164 : Forces 17 181 20 [1,3,0,17,16,14,8,10,19,9,15,12,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 55 ?_
  decide +kernel

theorem step177165 : Forces 17 181 20 [1,3,0,17,16,14,8,10,0,9,15,12,19,6,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step173720 : Forces 17 181 19 [1,3,0,17,16,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161717 : Forces 17 181 18 [1,3,0,17,16,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine advance 6 8 ?_ step173720
  decide +kernel

theorem step161718 : Forces 17 181 18 [1,3,0,0,16,14,8,10,17,9,15,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step161719 : Forces 17 181 18 [1,3,0,0,16,14,8,10,0,9,15,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137720 : Forces 17 181 17 [1,3,0,0,16,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step161715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161716⟩, step161717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137721 : Forces 17 181 17 [1,3,0,0,0,14,8,10,16,9,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a873525513c718838c2),(113,p 0x8506b06b563cd24418820c2),(847,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step137722 : Forces 17 181 17 [1,3,0,0,0,14,8,10,0,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109190 : Forces 17 181 16 [1,3,0,0,0,14,8,10,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step137717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137718⟩, step137719⟩, step137720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109191 : Forces 17 181 16 [1,3,0,0,0,14,8,10,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88254 : Forces 17 181 15 [1,3,0,0,0,14,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109186⟩, step109187⟩, step109188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109189⟩, True.intro⟩, step109190⟩, True.intro⟩, step109191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88255 : Forces 17 181 15 [1,3,0,0,0,0,8,10,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835874c5a862d22d6816b39544f2c518828c2),(666,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step88256 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab1cd519312816939545134518828c2),(2,p 0x4283583dab1ad5192d2814939344f2c518828c2),(2,p 0x35ad12948f2c91c318818c2),(5,p 0x25291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step88257 : Forces 17 181 15 [1,3,0,0,0,0,8,10,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71410 : Forces 17 181 14 [1,3,0,0,0,0,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88251⟩, step88252⟩, step88253⟩, step88254⟩, True.intro⟩, True.intro⟩, step88255⟩, True.intro⟩, step88256⟩, True.intro⟩, step88257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52710 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71410
  decide +kernel

theorem step52711 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,9,0,0,12,6,5,2] [] Required := by
  refine collision 6 8 12 14 18 ?_
  decide +kernel

theorem step28735 : Forces 17 181 12 [1,3,0,0,0,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52704⟩, step52705⟩, step52706⟩, step52707⟩, True.intro⟩, True.intro⟩, step52708⟩, True.intro⟩, step52709⟩, step52710⟩, step52711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11758 : Forces 17 181 11 [1,3,0,0,0,0,8,10,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28735
  decide +kernel

theorem step52712 : Forces 17 181 13 [1,3,0,0,0,0,8,0,10,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step52713 : Forces 17 181 13 [1,3,12,0,0,0,8,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step52714 : Forces 17 181 13 [1,3,0,12,0,0,8,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x8616cc5a862d254a41c99e39482c518828c2),(666,p 0x85d64c5a85ad254a41c89e314824418820c2),(667,p 0x192d6b1a294a),(1333,p 0x5ad6)] ?_
  decide +kernel

end Pure17L181
