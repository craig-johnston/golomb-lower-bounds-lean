import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22875 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282e51cc4cf34618830c2),(4,p 0x10c309ab5192d282e51cc44f34618830c2),(12,p 0x10c2e9ab5192d282a49cc44f34518828c2),(8,p 0x10b6c98b51729282641cc3cb24418820c2),(4,p 0x36cb25ad429292239cc3491c318818c2),(2,p 0x36c96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22876 : Forces 17 181 12 [1,3,11,0,0,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step22877 : Forces 17 181 12 [1,3,0,11,0,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10005 [(556,p 0x86184d5a8c98941728e626414834618830c2),(555,p 0x85b64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step43334 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,9,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step43335 : Forces 17 181 13 [1,3,12,0,11,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43336 : Forces 17 181 13 [1,3,0,12,11,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x430c26ad464c4a0b94730939441c834618830c2),(417,p 0x430c26ad464b4a0b94730839439c834618830c2),(208,p 0x430b662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step43337 : Forces 17 181 13 [1,3,0,0,11,10,12,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430c272d464b4a05a4e292614929134618830c2),(666,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step43338 : Forces 17 181 13 [1,3,0,0,11,10,0,6,12,9,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step43339 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,9,12,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step43340 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,9,0,12,0,8,5,2] [] Required := by
  refine priced 10000 [(513,p 0x42835884e5a8c98941728e612729134618830c2),(256,p 0x4283586cc5a8b96941524e610728d2c518828c2),(513,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step43341 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,9,0,0,12,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2184f5a8c98941728e612729134618830c2),(247,p 0x2174d5a8b96941524e610728d34618830c2),(124,p 0xdb25ad45ca4a0890730d24418820c2),(123,p 0xdb25ad454a4a0890730b1c318818c2),(247,p 0xdae5ad45494a0890730b1c318818c2),(124,p 0xdae5ad45494a088e730b1c318818c2),(123,p 0x32b96b51525281073891c318818c2)] ?_
  decide +kernel

theorem step22878 : Forces 17 181 12 [1,3,0,0,11,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step43334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43335⟩, step43336⟩, True.intro⟩, True.intro⟩, step43337⟩, True.intro⟩, step43338⟩, True.intro⟩, step43339⟩, step43340⟩, step43341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22879 : Forces 17 181 12 [1,3,0,0,0,10,11,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86184e5a8c98940b49c524c4d134618830c2),(513,p 0x42db262d454a4a04a4e3cb24418820c2),(256,p 0x1b64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step22880 : Forces 17 181 12 [1,3,0,0,0,10,0,6,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(530,p 0x86184d5a862d231682e51cc4cf34618830c2),(35,p 0x8616cc5a862d22d682a49cc44d2c518828c2),(36,p 0x86164c5a85ad22d682a49cc44d2c518828c2),(35,p 0x86164c5a85ad22d682a49cc3cd2c418820c2),(212,p 0x42eb262d42d692641cc3cd24418820c2),(35,p 0x42eb262d42d692641cc34d24418820c2),(106,p 0x42db25ad42d692641cc34b24418820c2),(212,p 0x1b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step43342 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,11,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step43343 : Forces 17 181 13 [1,3,12,0,0,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43344 : Forces 17 181 13 [1,3,0,12,0,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 10003 [(521,p 0x430a0c58e628c98941728e622414834618830c2),(104,p 0x42d98c58c628b96941320e61e314824418820c2),(104,p 0x42d98c58c628b94941320e61e314824418820c2),(104,p 0x42d98c58c628a94941320e61e314824418820c2),(105,p 0x42d98c58c628a94941320e61a314824418820c2),(104,p 0x42c98c58c628a94941120e61a314824418820c2),(104,p 0x1d64c62ca94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step43345 : Forces 17 181 13 [1,3,0,0,12,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(185,p 0x42e9ac58c628b96941320e610728d2c518828c2),(370,p 0xe98c61325281073891c318818c2),(185,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step43346 : Forces 17 181 13 [1,3,0,0,0,10,12,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0c58f628c98940b49c5a4c4d13c618830c2),(263,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(527,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step43347 : Forces 17 181 13 [1,3,0,0,0,10,0,6,12,9,11,0,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c58d628631231882e51cc4cf34618830c2),(1,p 0x10b66316318a2641cc3cb24418820c2),(1,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step43348 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,11,12,0,8,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step43349 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,11,0,12,8,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step22881 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step43342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43343⟩, step43344⟩, step43345⟩, True.intro⟩, step43346⟩, True.intro⟩, step43347⟩, True.intro⟩, True.intro⟩, step43348⟩, step43349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43350 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step43351 : Forces 17 181 13 [1,3,12,0,0,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43352 : Forces 17 181 13 [1,3,0,12,0,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 714 [(9,p 0x42835884e5a8c98941728e626414834618830c2),(19,p 0x42835884e5a8c98941728e622414834618830c2),(2,p 0x42835884d5a8c98941728e622414834618830c2),(7,p 0x42835874d5a8c98941728e622414834618830c2),(2,p 0x4283586cd5a8c96941528e622394834618830c2),(38,p 0x426b5864c5a8a94941320e61a314824418820c2),(3,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step81003 : Forces 17 181 15 [1,3,0,0,12,10,0,6,0,9,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step128191 : Forces 17 181 17 [1,3,14,0,12,10,0,6,0,9,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step128192 : Forces 17 181 17 [1,3,14,16,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step128193 : Forces 17 181 17 [1,3,14,0,12,10,16,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step128194 : Forces 17 181 17 [1,3,14,0,12,10,0,6,16,9,0,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step128195 : Forces 17 181 17 [1,3,14,0,12,10,0,6,0,9,16,11,0,8,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step128196 : Forces 17 181 17 [1,3,14,0,12,10,0,6,0,9,0,11,16,8,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3a6ad464b4a0a92730839468c41852082902),(645,p 0x3262d454a4a0890730739458841842082102),(323,p 0x192d6a2a4a504473982108)] ?_
  decide +kernel

theorem step101434 : Forces 17 181 16 [1,3,14,0,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128192⟩, True.intro⟩, True.intro⟩, step128193⟩, True.intro⟩, step128194⟩, True.intro⟩, step128195⟩, True.intro⟩, step128196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81004 : Forces 17 181 15 [1,3,14,0,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step101434
  decide +kernel

theorem step81005 : Forces 17 181 15 [1,3,0,14,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 82 [(2,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(1,p 0x2141ac3a6ad464b4a0a92730839439c834618830c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step81006 : Forces 17 181 15 [1,3,0,0,12,10,14,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(480,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(137,p 0x2141ac4272d464b4a0524e292612929134618830c2),(23,p 0x10a0d619316a2e5250292712930f34518828c2),(69,p 0x8506b0c98b515292812938d2c418820c2),(628,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step81007 : Forces 17 181 15 [1,3,0,0,12,10,0,6,14,9,0,11,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac426ad4316918b41728e612728f34618830c2),(277,p 0x2141ac3662d42d6916b41524e610728d2c518828c2),(278,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step81008 : Forces 17 181 15 [1,3,0,0,12,10,0,6,0,9,14,11,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x2141ac20d5906a8c98941728e612729134618830c2),(2,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step81009 : Forces 17 181 15 [1,3,0,0,12,10,0,6,0,9,0,11,14,8,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step64477 : Forces 17 181 14 [1,3,0,0,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step81003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81004⟩, step81005⟩, True.intro⟩, True.intro⟩, step81006⟩, True.intro⟩, step81007⟩, True.intro⟩, step81008⟩, True.intro⟩, step81009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43353 : Forces 17 181 13 [1,3,0,0,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step64477
  decide +kernel

theorem step43354 : Forces 17 181 13 [1,3,0,0,0,10,12,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(512,p 0x42835884e5a8c98940b49c524c4d134618830c2),(13,p 0x4283586cc5a8c96940a49c4a4c44f2c518828c2),(13,p 0x4283586cc5a8b96940a49c4a4c44d2c518828c2),(407,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(52,p 0x1d35ac3262d454a4a04a4e34b24418820c2),(289,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step43355 : Forces 17 181 13 [1,3,0,0,0,10,0,6,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 10001 [(157,p 0x42835884f5a86ad231682e51cc4cf34618830c2),(59,p 0x42835874d5a862d231682a51cc44d34618830c2),(647,p 0x4283586cc5a862d231682a51cc44d34518828c2),(78,p 0x4283586cc5a85ad22d682a49cc3cd24418820c2),(39,p 0x42735864c5a85ad22d682641cc34d24418820c2),(79,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step43356 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step43357 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22882 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step43350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43351⟩, step43352⟩, step43353⟩, True.intro⟩, step43354⟩, True.intro⟩, step43355⟩, True.intro⟩, step43356⟩, True.intro⟩, step43357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22883 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 9997 [(253,p 0x430a0b51931282e51cc4d134618830c2),(253,p 0x4309ab5192d282e51cc44f34618830c2),(422,p 0x3ac96b51729282641cc3cd24418820c2),(85,p 0x36c96b51529282241cc34b1c318818c2),(84,p 0x36b96b51525282239cc34b1c318818c2),(295,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9387 : Forces 17 181 11 [1,3,0,0,0,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22876⟩, step22877⟩, step22878⟩, True.intro⟩, step22879⟩, True.intro⟩, step22880⟩, True.intro⟩, step22881⟩, step22882⟩, step22883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22884 : Forces 17 181 12 [1,3,0,0,0,0,10,6,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931281693954cf34618830c2),(4,p 0x10c309ab5192d2816939544f34618830c2),(12,p 0x10c2e9ab5192d2814939344f34518828c2),(8,p 0x10b6c98b51729281293913cb24418820c2),(4,p 0x1b6592d6a14948f3491c318818c2),(2,p 0x6d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step22885 : Forces 17 181 12 [1,3,11,0,0,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step22886 : Forces 17 181 12 [1,3,0,11,0,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x86184e5a8c98940b49caa2414834618830c2),(357,p 0x8616cc5a8b96940a49c9a239482c518828c2),(357,p 0x85b64c5a8b94940949c89a294824418820c2),(358,p 0x325ad634529418c6)] ?_
  decide +kernel

theorem step22887 : Forces 17 181 12 [1,3,0,0,11,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(417,p 0x86184e5a8c98940b49ca92629134618830c2),(416,p 0x8616cc5a8b96940a49c990628d2c518828c2),(417,p 0x36cae5ad425290c63091c318818c2)] ?_
  decide +kernel

theorem step22888 : Forces 17 181 12 [1,3,0,0,0,11,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86184e5a8c98940b49c524c4d134618830c2),(513,p 0x42db262d454a4a04a4e3cb24418820c2),(256,p 0x1b64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step22889 : Forces 17 181 12 [1,3,0,0,0,0,10,6,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(181,p 0x86184e5a862d2316816b3954d134618830c2),(124,p 0x86184d5a862d2316816b3954cf34618830c2),(181,p 0x86184d5a862d2316816b39544f34618830c2),(22,p 0x430b662d42d6916b41344d34518828c2),(195,p 0x430b662d42d6916b41344d2c518828c2),(22,p 0x42eb662d42d6916b41144d2c518828c2),(123,p 0x216d9316a16b4913cb24418820c2),(124,p 0x10b6c98b51134b24418820c2),(7,p 0xeb2c96b51134924318818c2),(65,p 0xdb2b96b50d2c91c318818c2),(15,p 0x36c96b58d2c91c318818c2),(65,p 0x6d92d6b1a294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step22890 : Forces 17 181 12 [1,3,0,0,0,0,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(247,p 0x861418b1cc51931281693954d134618830c2),(165,p 0x861418b1cc519312816939545134618830c2),(82,p 0x861398b1ac5192d281693934512c518828c2),(82,p 0x861398b1ac5172d2816939344f2c518828c2),(82,p 0x861358b18c5172d2814939344f2c518828c2),(247,p 0x85b318b18c51729281293913cb24418820c2),(453,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step43358 : Forces 17 181 13 [1,3,0,0,0,0,10,6,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step43359 : Forces 17 181 13 [1,3,12,0,0,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43360 : Forces 17 181 13 [1,3,0,12,0,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835884e5a8c98940b49caa2414834618830c2),(357,p 0x4283586cc5a8c96940a49c9a239482c518828c2),(179,p 0x42735864c5a8a94940949c89a294824418820c2),(178,p 0x3e6b5864c5a8a94940949c89a294824418820c2),(358,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step43361 : Forces 17 181 13 [1,3,0,0,12,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10005 [(417,p 0x42835884e5a8c98940b49ca92629134618830c2),(231,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(232,p 0x4283586cc5a8b96940a49c890628d2c518828c2),(277,p 0xb5ac318c1c318818c2)] ?_
  decide +kernel

theorem step43362 : Forces 17 181 13 [1,3,0,0,0,12,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(512,p 0x42835884e5a8c98940b49c524c4d134618830c2),(13,p 0x4283586cc5a8c96940a49c4a4c44f2c518828c2),(13,p 0x4283586cc5a8b96940a49c4a4c44d2c518828c2),(407,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(52,p 0x1d35ac3262d454a4a04a4e34b24418820c2),(289,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step43363 : Forces 17 181 13 [1,3,0,0,0,0,10,6,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 10001 [(181,p 0x42835884e5a862d2316816b3954d134618830c2),(124,p 0x42835884d5a862d2316816b3954cf34618830c2),(181,p 0x42835884d5a862d2316816b39544f34618830c2),(22,p 0x2141ac3662d42d6916b41344d34518828c2),(195,p 0x2141ac3662d42d6916b41344d2c518828c2),(22,p 0x2139ac3662d42d6916b41144d2c518828c2),(123,p 0x109ad619316a16b4913cb24418820c2),(124,p 0x84d6b0c98b51134b24418820c2),(7,p 0xe6b4c96b51134924318818c2),(65,p 0xd6b4b96b50d2c91c318818c2),(15,p 0x35ad16b58d2c91c318818c2),(65,p 0x6b5a2d6b1a294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step43364 : Forces 17 181 13 [1,3,0,0,0,0,10,6,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 9999 [(213,p 0x42835841ab20d51931281893974d13c618830c2),(213,p 0x42835841ab1cd51931281693954d134618830c2),(212,p 0x42835841ab1ad519312816939544f34518828c2),(851,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step43365 : Forces 17 181 13 [1,3,0,0,0,0,10,6,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step22891 : Forces 17 181 12 [1,3,0,0,0,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step43358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43359⟩, step43360⟩, step43361⟩, step43362⟩, True.intro⟩, True.intro⟩, step43363⟩, True.intro⟩, step43364⟩, True.intro⟩, step43365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22892 : Forces 17 181 12 [1,3,0,0,0,0,10,6,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 10001 [(345,p 0x4309cb5192d281693954d134518828c2),(345,p 0x42e9ab5172d2814939344f34518828c2),(344,p 0x36c98b51729281293913cb24418820c2),(345,p 0x192d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9388 : Forces 17 181 11 [1,3,0,0,0,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22885⟩, step22886⟩, step22887⟩, step22888⟩, True.intro⟩, True.intro⟩, step22889⟩, True.intro⟩, step22890⟩, step22891⟩, step22892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9389 : Forces 17 181 11 [1,3,0,0,0,0,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(25,p 0x10c30a0b50e5a46ad05d54cf34618830c2),(462,p 0x10c309ab50c5a462d05d54cf34618830c2),(25,p 0x10c309ab50c5a462d05d544d2c518828c2),(233,p 0x10c2c98b50b5a45ad05533cd2c518828c2),(32,p 0x85b64c5a85ad24d13cd24418820c2),(168,p 0x85b64c5a85ad24d13cb24418820c2),(32,p 0x85b64b5a85ad24d134b24418820c2),(5,p 0x42dae5ad44d134b1c318818c2),(142,p 0xdb25ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step22893 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step22894 : Forces 17 181 12 [1,3,11,0,0,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step22895 : Forces 17 181 12 [1,3,0,11,0,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0x861418b1cc51931282eaa2414834618830c2),(527,p 0x85b318b18c51729282689a31482c418820c2)] ?_
  decide +kernel

theorem step43366 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step43367 : Forces 17 181 13 [1,3,12,0,11,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43368 : Forces 17 181 13 [1,3,0,12,11,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0x430a0c58e628c989417548314418834618830c2),(1,p 0x42e9ac58c628b96941544831431882c518828c2)] ?_
  decide +kernel

theorem step43369 : Forces 17 181 13 [1,3,0,0,11,12,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(185,p 0x42e9ac58c628b96941320e610728d2c518828c2),(370,p 0xe98c61325281073891c318818c2),(185,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step43370 : Forces 17 181 13 [1,3,0,0,11,0,12,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(453,p 0x430a0c58e628c98940b49ca92629134618830c2),(130,p 0x4309ec58d628b96940b49c990628f2c518828c2),(194,p 0x42e9ac58c628b96940a49c890628d2c518828c2),(64,p 0x10b263165494a078c628b1c318818c2),(130,p 0xd98c61325280c63091c318818c2),(356,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step43371 : Forces 17 181 13 [1,3,0,0,11,0,0,6,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(181,p 0x430a0c58e628631231882ea92629134618830c2),(124,p 0x430a0c58d628631231882ea92628f34618830c2),(181,p 0x430a0c58d628631231882ea90628f34618830c2),(22,p 0x10c26b16318a2a990628d34518828c2),(195,p 0x10c26b16318a2a990628d2c518828c2),(22,p 0x10ba6b16318a2a890628d2c518828c2),(123,p 0x10b66316318a2688e628b24418820c2),(124,p 0x10b66316318a2288c628b24418820c2),(7,p 0x759318b2288c628924318818c2),(80,p 0x6cc63088c63091c318818c2),(65,p 0x1b318c22318c1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step43372 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 9998 [(12,p 0x42835841ab20d51b312832a94629134618830c2),(574,p 0x42835841ab1cd51931282ea90629134618830c2),(49,p 0x42835841ab1cd51931282e990628d2c518828c2),(85,p 0x213dac1ad5992d282a890628d2c518828c2),(196,p 0x1cd69525282268c62891c318818c2),(390,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step43373 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x21418b20c51931282ea92629134618830c2),(494,p 0x21398b1ac5172d282a890628d2c518828c2),(864,p 0x18c61525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22896 : Forces 17 181 12 [1,3,0,0,11,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step43366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43367⟩, step43368⟩, True.intro⟩, step43369⟩, step43370⟩, True.intro⟩, step43371⟩, True.intro⟩, True.intro⟩, step43372⟩, step43373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43374 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step43375 : Forces 17 181 13 [1,3,12,0,0,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43376 : Forces 17 181 13 [1,3,0,12,0,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(521,p 0x430a0c58e628c98941728e622414834618830c2),(104,p 0x42d98c58c628b96941320e61e314824418820c2),(104,p 0x42d98c58c628b94941320e61e314824418820c2),(104,p 0x42d98c58c628a94941320e61e314824418820c2),(105,p 0x42d98c58c628a94941320e61a314824418820c2),(104,p 0x42c98c58c628a94941120e61a314824418820c2),(104,p 0x1d64c62ca94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step43377 : Forces 17 181 13 [1,3,0,0,12,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(185,p 0x42e9ac58c628b96941320e610728d2c518828c2),(370,p 0xe98c61325281073891c318818c2),(185,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step43378 : Forces 17 181 13 [1,3,0,0,0,11,12,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0c58f628c98940b49c5a4c4d13c618830c2),(263,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(527,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step43379 : Forces 17 181 13 [1,3,0,0,0,11,0,6,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c58d628631231882e51cc4cf34618830c2),(1,p 0x10b66316318a2641cc3cb24418820c2),(1,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step43380 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step43381 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 10005 [(213,p 0x21418b20c51931282e51cc4d134618830c2),(213,p 0x21418b1cc5192d282e51cc44f34618830c2),(425,p 0x1d358b18c5172d282641cc44d2c418820c2),(213,p 0xd98c59729282241cc34b24418820c2),(213,p 0x18c61325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step22897 : Forces 17 181 12 [1,3,0,0,0,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step43374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43375⟩, step43376⟩, step43377⟩, True.intro⟩, step43378⟩, True.intro⟩, step43379⟩, True.intro⟩, True.intro⟩, step43380⟩, step43381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22898 : Forces 17 181 12 [1,3,0,0,0,0,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(261,p 0x861418b1cc51931281693954d134618830c2),(197,p 0x861418b1cc519312816939545134618830c2),(130,p 0x861398b1ac5172d2816939344f2c518828c2),(66,p 0x85d358b18c5172d2814939144d2c518828c2),(261,p 0x85b318b18c51729281293913cb24418820c2),(392,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step22899 : Forces 17 181 12 [1,3,0,0,0,0,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 9996 [(102,p 0x861418b1ec50c62463105d54d13c618830c2),(204,p 0x861418b1ac50c62463105d54cf34618830c2),(170,p 0x861418b1ac50c62463105d544f34618830c2),(102,p 0x2184d62c6b1455344d34518828c2),(136,p 0x2184d62c631455344d2c518828c2),(170,p 0x216cc62c63144d13cb24418820c2),(68,p 0x216cc62c631445134b24418820c2),(170,p 0x36631844d2c91c318818c2)] ?_
  decide +kernel

theorem step22900 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa3262506554d134618830c2),(1,p 0x8506b0835635aa3262505d544f34618830c2),(1,p 0x1d35ac2a525045134b24418820c2),(1,p 0xd6b44a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step22901 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 9 11 12 14 19 ?_
  decide +kernel

theorem step9390 : Forces 17 181 11 [1,3,0,0,0,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22894⟩, step22895⟩, step22896⟩, step22897⟩, step22898⟩, True.intro⟩, step22899⟩, True.intro⟩, True.intro⟩, step22900⟩, step22901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22902 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step22903 : Forces 17 181 12 [1,3,11,0,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step22904 : Forces 17 181 12 [1,3,0,11,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(370,p 0x8506b109cb51931282eaa2414834618830c2),(371,p 0x8506b0d98b5192d282a9a239482c518828c2),(370,p 0x7cd6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step22905 : Forces 17 181 12 [1,3,0,0,11,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b109cb51931282ea92629134618830c2),(145,p 0x8506b0d98b5192d282a990628d2c518828c2),(290,p 0x8506b0d98b5172d282a890628d2c518828c2),(144,p 0x5ad625291e318c1c318818c2),(145,p 0x2d6b1e318c1c318818c2)] ?_
  decide +kernel

theorem step43382 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step43383 : Forces 17 181 13 [1,3,12,0,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43384 : Forces 17 181 13 [1,3,0,12,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 714 [(9,p 0x42835884e5a8c98941728e626414834618830c2),(19,p 0x42835884e5a8c98941728e622414834618830c2),(2,p 0x42835884d5a8c98941728e622414834618830c2),(7,p 0x42835874d5a8c98941728e622414834618830c2),(2,p 0x4283586cd5a8c96941528e622394834618830c2),(38,p 0x426b5864c5a8a94941320e61a314824418820c2),(3,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step81010 : Forces 17 181 15 [1,3,0,0,12,11,0,6,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step128197 : Forces 17 181 17 [1,3,14,0,12,11,0,6,0,9,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step128198 : Forces 17 181 17 [1,3,14,16,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x109ad619316a2e52504c839839ca)] ?_
  decide +kernel

theorem step128199 : Forces 17 181 17 [1,3,14,0,12,11,16,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step128200 : Forces 17 181 17 [1,3,14,0,12,11,0,6,16,9,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step128201 : Forces 17 181 17 [1,3,14,0,12,11,0,6,0,9,16,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b5464c4a0a94730839478c41862083102),(769,p 0x94a439ce),(770,p 0x39ce)] ?_
  decide +kernel

theorem step128202 : Forces 17 181 17 [1,3,14,0,12,11,0,6,0,9,0,10,16,8,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3a6ad464b4a0a92730839468c41852082902),(645,p 0x3262d454a4a0890730739458841842082102),(323,p 0x192d6a2a4a504473982108)] ?_
  decide +kernel

theorem step101435 : Forces 17 181 16 [1,3,14,0,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step128197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128198⟩, True.intro⟩, True.intro⟩, step128199⟩, True.intro⟩, step128200⟩, True.intro⟩, step128201⟩, True.intro⟩, step128202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81011 : Forces 17 181 15 [1,3,14,0,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step101435
  decide +kernel

theorem step81012 : Forces 17 181 15 [1,3,0,14,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 82 [(2,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(1,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(1,p 0x2141ac3a6ad464b4a0a92730839439c834618830c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step81013 : Forces 17 181 15 [1,3,0,0,12,11,14,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(448,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(192,p 0x2141ac4272d464c4a0524e292612929134618830c2),(21,p 0x2141ac3662d464b4a0524e292612929134618830c2),(107,p 0x8506b0c98b515292812938d2c418820c2),(1322,p 0x18c6)] ?_
  decide +kernel

theorem step81014 : Forces 17 181 15 [1,3,0,0,12,11,0,6,14,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step81015 : Forces 17 181 15 [1,3,0,0,12,11,0,6,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step81016 : Forces 17 181 15 [1,3,0,0,12,11,0,6,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step64478 : Forces 17 181 14 [1,3,0,0,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81011⟩, step81012⟩, True.intro⟩, True.intro⟩, step81013⟩, True.intro⟩, step81014⟩, True.intro⟩, step81015⟩, True.intro⟩, step81016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43385 : Forces 17 181 13 [1,3,0,0,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step64478
  decide +kernel

theorem step43386 : Forces 17 181 13 [1,3,0,0,0,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(512,p 0x42835884e5a8c98940b49c524c4d134618830c2),(13,p 0x4283586cc5a8c96940a49c4a4c44f2c518828c2),(13,p 0x4283586cc5a8b96940a49c4a4c44d2c518828c2),(407,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(52,p 0x1d35ac3262d454a4a04a4e34b24418820c2),(289,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step43387 : Forces 17 181 13 [1,3,0,0,0,11,0,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(157,p 0x42835884f5a86ad231682e51cc4cf34618830c2),(59,p 0x42835874d5a862d231682a51cc44d34618830c2),(647,p 0x4283586cc5a862d231682a51cc44d34518828c2),(78,p 0x4283586cc5a85ad22d682a49cc3cd24418820c2),(39,p 0x42735864c5a85ad22d682641cc34d24418820c2),(79,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step43388 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step43389 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22906 : Forces 17 181 12 [1,3,0,0,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step43382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43383⟩, step43384⟩, step43385⟩, True.intro⟩, step43386⟩, True.intro⟩, step43387⟩, True.intro⟩, step43388⟩, True.intro⟩, step43389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43390 : Forces 17 181 13 [1,3,0,0,0,0,11,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step43391 : Forces 17 181 13 [1,3,12,0,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step43392 : Forces 17 181 13 [1,3,0,12,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835884e5a8c98940b49caa2414834618830c2),(357,p 0x4283586cc5a8c96940a49c9a239482c518828c2),(179,p 0x42735864c5a8a94940949c89a294824418820c2),(178,p 0x3e6b5864c5a8a94940949c89a294824418820c2),(358,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step43393 : Forces 17 181 13 [1,3,0,0,12,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(417,p 0x42835884e5a8c98940b49ca92629134618830c2),(231,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(232,p 0x4283586cc5a8b96940a49c890628d2c518828c2),(277,p 0xb5ac318c1c318818c2)] ?_
  decide +kernel

theorem step43394 : Forces 17 181 13 [1,3,0,0,0,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(512,p 0x42835884e5a8c98940b49c524c4d134618830c2),(13,p 0x4283586cc5a8c96940a49c4a4c44f2c518828c2),(13,p 0x4283586cc5a8b96940a49c4a4c44d2c518828c2),(407,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(52,p 0x1d35ac3262d454a4a04a4e34b24418820c2),(289,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step43395 : Forces 17 181 13 [1,3,0,0,0,0,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(181,p 0x42835884e5a862d2316816b3954d134618830c2),(124,p 0x42835884d5a862d2316816b3954cf34618830c2),(181,p 0x42835884d5a862d2316816b39544f34618830c2),(22,p 0x2141ac3662d42d6916b41344d34518828c2),(195,p 0x2141ac3662d42d6916b41344d2c518828c2),(22,p 0x2139ac3662d42d6916b41144d2c518828c2),(123,p 0x109ad619316a16b4913cb24418820c2),(124,p 0x84d6b0c98b51134b24418820c2),(7,p 0xe6b4c96b51134924318818c2),(65,p 0xd6b4b96b50d2c91c318818c2),(15,p 0x35ad16b58d2c91c318818c2),(65,p 0x6b5a2d6b1a294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step43396 : Forces 17 181 13 [1,3,0,0,0,0,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(213,p 0x42835841ab20d51931281893974d13c618830c2),(213,p 0x42835841ab1cd51931281693954d134618830c2),(212,p 0x42835841ab1ad519312816939544f34518828c2),(851,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step43397 : Forces 17 181 13 [1,3,0,0,0,0,11,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step22907 : Forces 17 181 12 [1,3,0,0,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step43390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43391⟩, step43392⟩, step43393⟩, step43394⟩, True.intro⟩, True.intro⟩, step43395⟩, True.intro⟩, step43396⟩, True.intro⟩, step43397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22908 : Forces 17 181 12 [1,3,0,0,0,0,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(449,p 0x8506b109ab50c5a462d05d54cf34618830c2),(225,p 0x8506b0e9ab50c5a45ad055344f34518828c2),(225,p 0x42735864c5a85ad255134d24418820c2),(225,p 0xd6b45ad644d2c91c318818c2),(112,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step22909 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa3262506554d134618830c2),(1,p 0x8506b0835635aa3262505d544f34618830c2),(1,p 0x1d35ac2a525045134b24418820c2),(1,p 0xd6b44a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step22910 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step9391 : Forces 17 181 11 [1,3,0,0,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step22902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22903⟩, step22904⟩, step22905⟩, step22906⟩, step22907⟩, True.intro⟩, step22908⟩, True.intro⟩, step22909⟩, True.intro⟩, step22910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9392 : Forces 17 181 11 [1,3,0,0,0,0,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x85d356a2e5a5055344d2c518828c2),(1,p 0x85b316a2e5a5055144d2c518828c2),(1,p 0x759316a2e5a504d13cd24418820c2),(1,p 0x1a294a)] ?_
  decide +kernel

end Pure17L181
