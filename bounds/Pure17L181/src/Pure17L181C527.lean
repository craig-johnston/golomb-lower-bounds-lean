import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22470 : Forces 17 181 12 [1,3,0,0,10,0,0,6,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282ea92628f34618830c2),(4,p 0x10c309ab5192d282ea90628f34618830c2),(12,p 0x10c2e9ab5192d282a990628f34518828c2),(8,p 0x10b6c98b51729282688e628b24418820c2),(4,p 0x36cb25ad429292278c62891c318818c2),(2,p 0x36c96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step22471 : Forces 17 181 12 [1,3,11,0,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step22472 : Forces 17 181 12 [1,3,0,11,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(100,p 0x86174d5a8c989417549314418834618830c2),(12,p 0x86174d5a8c9694154c8314398834618830c2),(734,p 0x86174d5a8c9694154c8314398834518828c2),(12,p 0x85b64c5a8b969415448314398834518828c2),(125,p 0x85b64c5a8b96941544831431882c518828c2),(12,p 0x36cb25ad454a4a089e318a24418820c2)] ?_
  decide +kernel

theorem step42918 : Forces 17 181 13 [1,3,0,0,10,11,0,6,0,8,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42919 : Forces 17 181 13 [1,3,12,0,10,11,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42920 : Forces 17 181 13 [1,3,0,12,10,11,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 9997 [(208,p 0x430c26ad464c4a0b94730939441c834618830c2),(417,p 0x430c26ad464b4a0b94730839439c834618830c2),(208,p 0x430b662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step42921 : Forces 17 181 13 [1,3,0,0,10,11,12,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430c272d464b4a05a4e292614929134618830c2),(666,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step42922 : Forces 17 181 13 [1,3,0,0,10,11,0,6,12,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(377,p 0x430c26ad4316918b41728e612728f34618830c2),(378,p 0x430ba6ad4316916b41524e610728f34518828c2),(377,p 0x7595cb5a888e730b1c318818c2),(189,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step42923 : Forces 17 181 13 [1,3,0,0,10,11,0,6,0,8,12,0,0,9,5,2] [] Required := by
  refine priced 10001 [(513,p 0x430a0c58e628c98941728e612729134618830c2),(256,p 0x42f9ac58c628b96941320e610728d2c518828c2),(257,p 0xe98c61525281073891c318818c2),(256,p 0x36631825291073891c318818c2)] ?_
  decide +kernel

theorem step42924 : Forces 17 181 13 [1,3,0,0,10,11,0,6,0,8,0,12,0,9,5,2] [] Required := by
  refine priced 10000 [(513,p 0x42835884e5a8c98941728e612729134618830c2),(256,p 0x4283586cc5a8b96941524e610728d2c518828c2),(513,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42925 : Forces 17 181 13 [1,3,0,0,10,11,0,6,0,8,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step22473 : Forces 17 181 12 [1,3,0,0,10,11,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42919⟩, step42920⟩, True.intro⟩, True.intro⟩, step42921⟩, True.intro⟩, step42922⟩, True.intro⟩, step42923⟩, step42924⟩, step42925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22474 : Forces 17 181 12 [1,3,0,0,10,0,11,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(417,p 0x86184e5a8c98940b49ca92629134618830c2),(416,p 0x8616cc5a8b96940a49c990628d2c518828c2),(417,p 0x36cae5ad425290c63091c318818c2)] ?_
  decide +kernel

theorem step22475 : Forces 17 181 12 [1,3,0,0,10,0,0,6,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0x86184d5a862d231682ea92628f34618830c2),(445,p 0x8616cc5a85ad22d682a990628d2c518828c2),(222,p 0x1b64b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step42926 : Forces 17 181 13 [1,3,0,0,10,0,0,6,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step42927 : Forces 17 181 13 [1,3,12,0,10,0,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42928 : Forces 17 181 13 [1,3,0,12,10,0,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 4999 [(95,p 0x430a0c58e628c989417549314418834618830c2),(286,p 0x4309cc58d628c9694154c8314398834518828c2),(95,p 0x42d98c58c628b96941544831431882c518828c2),(48,p 0x36631825291e318c1c318818c2)] ?_
  decide +kernel

theorem step42929 : Forces 17 181 13 [1,3,0,0,10,12,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(513,p 0x430a0c58e628c98941728e612729134618830c2),(256,p 0x42f9ac58c628b96941320e610728d2c518828c2),(257,p 0xe98c61525281073891c318818c2),(256,p 0x36631825291073891c318818c2)] ?_
  decide +kernel

theorem step42930 : Forces 17 181 13 [1,3,0,0,10,0,12,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x430a0c58f628c98940b49ca92629134618830c2),(218,p 0x430a0c58e628c98940b49ca92629134618830c2),(217,p 0x4309ac58c628b96940a49c890628d2c518828c2),(218,p 0x42e98c58c628b96940a49c890628d2c418820c2),(434,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step42931 : Forces 17 181 13 [1,3,0,0,10,0,0,6,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 9996 [(102,p 0x430a0c58f628631231882ea9262913c618830c2),(204,p 0x430a0c58d628631231882ea92628f34618830c2),(170,p 0x430a0c58d628631231882ea90628f34618830c2),(102,p 0x10c26b16358a2a990628d34518828c2),(136,p 0x10c26b16318a2a990628d2c518828c2),(170,p 0x10b66316318a2688e628b24418820c2),(68,p 0x10b66316318a2288c628b24418820c2),(170,p 0x6cc63088c63091c318818c2)] ?_
  decide +kernel

theorem step42932 : Forces 17 181 13 [1,3,0,0,10,0,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine priced 9998 [(12,p 0x42835841ab20d51b312832a94629134618830c2),(574,p 0x42835841ab1cd51931282ea90629134618830c2),(49,p 0x42835841ab1cd51931282e990628d2c518828c2),(85,p 0x213dac1ad5992d282a890628d2c518828c2),(196,p 0x1cd69525282268c62891c318818c2),(390,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step42933 : Forces 17 181 13 [1,3,0,0,10,0,0,6,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x21418b20c51931282ea92629134618830c2),(494,p 0x21398b1ac5172d282a890628d2c518828c2),(864,p 0x18c61525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22476 : Forces 17 181 12 [1,3,0,0,10,0,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42927⟩, step42928⟩, True.intro⟩, step42929⟩, step42930⟩, True.intro⟩, step42931⟩, True.intro⟩, True.intro⟩, step42932⟩, step42933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22477 : Forces 17 181 12 [1,3,0,0,10,0,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b109cb51931282ea92629134618830c2),(145,p 0x8506b0d98b5192d282a990628d2c518828c2),(290,p 0x8506b0d98b5172d282a890628d2c518828c2),(144,p 0x5ad625291e318c1c318818c2),(145,p 0x2d6b1e318c1c318818c2)] ?_
  decide +kernel

theorem step22478 : Forces 17 181 12 [1,3,0,0,10,0,0,6,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0b51b31282ea92629134618830c2),(4,p 0x42d98b5172d282a890628d2c518828c2),(1,p 0x32b96b51529282268c62891c318818c2)] ?_
  decide +kernel

theorem step9246 : Forces 17 181 11 [1,3,0,0,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22471⟩, step22472⟩, True.intro⟩, step22473⟩, step22474⟩, True.intro⟩, step22475⟩, True.intro⟩, step22476⟩, step22477⟩, step22478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22479 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282e51cc4cf34618830c2),(4,p 0x10c309ab5192d282e51cc44f34618830c2),(12,p 0x10c2e9ab5192d282a49cc44f34518828c2),(8,p 0x10b6c98b51729282641cc3cb24418820c2),(4,p 0x36cb25ad429292239cc3491c318818c2),(2,p 0x36c96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22480 : Forces 17 181 12 [1,3,11,0,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step22481 : Forces 17 181 12 [1,3,0,11,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x86184d5a8c98941728e622414834618830c2),(555,p 0x85b64c5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step42934 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,8,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42935 : Forces 17 181 13 [1,3,12,0,11,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42936 : Forces 17 181 13 [1,3,0,12,11,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 9997 [(208,p 0x430c26ad464c4a0b94730939441c834618830c2),(417,p 0x430c26ad464b4a0b94730839439c834618830c2),(208,p 0x430b662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step42937 : Forces 17 181 13 [1,3,0,0,11,10,12,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430c272d464b4a05a4e292614929134618830c2),(666,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step42938 : Forces 17 181 13 [1,3,0,0,11,10,0,6,12,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(377,p 0x430c26ad4316918b41728e612728f34618830c2),(378,p 0x430ba6ad4316916b41524e610728f34518828c2),(377,p 0x7595cb5a888e730b1c318818c2),(189,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step42939 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,8,12,0,0,9,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0c58e628c98941728e612729134618830c2),(196,p 0x216cc62cb94941120e60e728d24418820c2),(196,p 0xe98c61325281073891c318818c2),(393,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step64298 : Forces 17 181 14 [1,3,0,0,11,10,0,6,0,8,0,12,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step64299 : Forces 17 181 14 [1,3,13,0,11,10,0,6,0,8,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step64300 : Forces 17 181 14 [1,3,0,13,11,10,0,6,0,8,0,12,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(1,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(2,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(1,p 0x2141ac3662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step64301 : Forces 17 181 14 [1,3,0,0,11,10,13,6,0,8,0,12,0,9,5,2] [] Required := by
  refine priced 10002 [(95,p 0x2141ac4282d464c4a05a4e292614929134618830c2),(334,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(95,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(238,p 0x10a0d61b316a2e5250292712930d2c518828c2),(333,p 0x6b5a2d6b1294891c318818c2),(191,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step64302 : Forces 17 181 14 [1,3,0,0,11,10,0,6,13,8,0,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step64303 : Forces 17 181 14 [1,3,0,0,11,10,0,6,0,8,13,12,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step64304 : Forces 17 181 14 [1,3,0,0,11,10,0,6,0,8,0,12,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step42940 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,8,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step64298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64299⟩, step64300⟩, True.intro⟩, True.intro⟩, step64301⟩, True.intro⟩, step64302⟩, True.intro⟩, step64303⟩, True.intro⟩, step64304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42941 : Forces 17 181 13 [1,3,0,0,11,10,0,6,0,8,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step22482 : Forces 17 181 12 [1,3,0,0,11,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42935⟩, step42936⟩, True.intro⟩, True.intro⟩, step42937⟩, True.intro⟩, step42938⟩, True.intro⟩, step42939⟩, step42940⟩, step42941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22483 : Forces 17 181 12 [1,3,0,0,0,10,11,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(513,p 0x86184e5a8c98940b49c524c4d134618830c2),(513,p 0x42db262d454a4a04a4e3cb24418820c2),(256,p 0x1b64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step22484 : Forces 17 181 12 [1,3,0,0,0,10,0,6,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(530,p 0x86184d5a862d231682e51cc4cf34618830c2),(35,p 0x8616cc5a862d22d682a49cc44d2c518828c2),(36,p 0x86164c5a85ad22d682a49cc44d2c518828c2),(35,p 0x86164c5a85ad22d682a49cc3cd2c418820c2),(212,p 0x42eb262d42d692641cc3cd24418820c2),(35,p 0x42eb262d42d692641cc34d24418820c2),(106,p 0x42db25ad42d692641cc34b24418820c2),(212,p 0x1b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step42942 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42943 : Forces 17 181 13 [1,3,12,0,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42944 : Forces 17 181 13 [1,3,0,12,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10003 [(521,p 0x430a0c58e628c98941728e622414834618830c2),(104,p 0x42d98c58c628b96941320e61e314824418820c2),(104,p 0x42d98c58c628b94941320e61e314824418820c2),(104,p 0x42d98c58c628a94941320e61e314824418820c2),(105,p 0x42d98c58c628a94941320e61a314824418820c2),(104,p 0x42c98c58c628a94941120e61a314824418820c2),(104,p 0x1d64c62ca94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step42945 : Forces 17 181 13 [1,3,0,0,12,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(277,p 0x42d98c58c628b94941120e60e728d24418820c2),(139,p 0xe98c61525281073891c318818c2),(139,p 0x3a631825291073891c318818c2),(278,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step42946 : Forces 17 181 13 [1,3,0,0,0,10,12,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0c58f628c98940b49c5a4c4d13c618830c2),(263,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(527,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step42947 : Forces 17 181 13 [1,3,0,0,0,10,0,6,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c58d628631231882e51cc4cf34618830c2),(1,p 0x10b66316318a2641cc3cb24418820c2),(1,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step42948 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step42949 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 10005 [(331,p 0x21418b20c51b31282e59cc4d134618830c2),(55,p 0x21418b1cc5172d282e51cc45134618830c2),(496,p 0x1b318b18c51729282241cc3cd24418820c2),(275,p 0x1b318b18c51729282241cc34b24418820c2),(248,p 0x631825292239cc3491c318818c2)] ?_
  decide +kernel

theorem step22485 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42943⟩, step42944⟩, step42945⟩, True.intro⟩, step42946⟩, True.intro⟩, step42947⟩, True.intro⟩, True.intro⟩, step42948⟩, step42949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42950 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42951 : Forces 17 181 13 [1,3,12,0,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42952 : Forces 17 181 13 [1,3,0,12,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 714 [(9,p 0x42835884e5a8c98941728e626414834618830c2),(19,p 0x42835884e5a8c98941728e622414834618830c2),(2,p 0x42835884d5a8c98941728e622414834618830c2),(7,p 0x42835874d5a8c98941728e622414834618830c2),(2,p 0x4283586cd5a8c96941528e622394834618830c2),(38,p 0x426b5864c5a8a94941320e61a314824418820c2),(3,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step64305 : Forces 17 181 14 [1,3,0,0,12,10,0,6,0,8,0,11,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step64306 : Forces 17 181 14 [1,3,13,0,12,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step64307 : Forces 17 181 14 [1,3,0,13,12,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(1,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(2,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(1,p 0x2141ac3662d45cb4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step64308 : Forces 17 181 14 [1,3,0,0,12,10,13,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10002 [(95,p 0x2141ac4282d464c4a05a4e292614929134618830c2),(334,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(95,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(238,p 0x10a0d61b316a2e5250292712930d2c518828c2),(333,p 0x6b5a2d6b1294891c318818c2),(191,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step64309 : Forces 17 181 14 [1,3,0,0,12,10,0,6,13,8,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(31,p 0x2141ac426ad4316918b41728e614729134618830c2),(440,p 0x2141ac426ad4316918b41728e612728f34618830c2),(31,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(204,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(31,p 0x2141ac3662d4316916b41524e610728f34518828c2),(79,p 0x10a0d619316a16b49524e610728d24418820c2),(384,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step64310 : Forces 17 181 14 [1,3,0,0,12,10,0,6,0,8,13,11,0,9,5,2] [] Required := by
  refine priced 9999 [(213,p 0x2141ac20d5906a8c98941728e612729134618830c2),(71,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(354,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(71,p 0x2141ac1cd58d6a8c98941524e610728f34618830c2),(213,p 0x6b5a25291073891c318818c2),(71,p 0x6b5a25290e73891c318818c2),(213,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step64311 : Forces 17 181 14 [1,3,0,0,12,10,0,6,0,8,0,11,13,9,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step42953 : Forces 17 181 13 [1,3,0,0,12,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step64305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64306⟩, step64307⟩, True.intro⟩, True.intro⟩, step64308⟩, True.intro⟩, step64309⟩, True.intro⟩, step64310⟩, True.intro⟩, step64311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42954 : Forces 17 181 13 [1,3,0,0,0,10,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835884e5a8c98940b49c524c4d134618830c2),(513,p 0x2135ac3262d454a4a04a4e3cb24418820c2),(256,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step42955 : Forces 17 181 13 [1,3,0,0,0,10,0,6,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 10001 [(157,p 0x42835884f5a86ad231682e51cc4cf34618830c2),(59,p 0x42835874d5a862d231682a51cc44d34618830c2),(647,p 0x4283586cc5a862d231682a51cc44d34518828c2),(78,p 0x4283586cc5a85ad22d682a49cc3cd24418820c2),(39,p 0x42735864c5a85ad22d682641cc34d24418820c2),(79,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step42956 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step42957 : Forces 17 181 13 [1,3,0,0,0,10,0,6,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22486 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42951⟩, step42952⟩, step42953⟩, True.intro⟩, step42954⟩, True.intro⟩, step42955⟩, True.intro⟩, step42956⟩, True.intro⟩, step42957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22487 : Forces 17 181 12 [1,3,0,0,0,10,0,6,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 10002 [(95,p 0x4309eb51b31282e51cc4d134618830c2),(191,p 0x4309eb5192d282e51cc4d134618830c2),(190,p 0x42e9ab5172d282a49cc44d34518828c2),(191,p 0x42d9ab5172d282a49cc44d2c518828c2),(190,p 0x36c96b5172d282241cc34d24418820c2),(95,p 0x36c96b51529282241cc34b24318818c2),(286,p 0x36c96b51525282241cc34b24318818c2),(95,p 0x36b96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9247 : Forces 17 181 11 [1,3,0,0,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22480⟩, step22481⟩, step22482⟩, True.intro⟩, step22483⟩, True.intro⟩, step22484⟩, True.intro⟩, step22485⟩, step22486⟩, step22487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9248 : Forces 17 181 11 [1,3,0,0,0,0,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 13 16 16 ?_
  decide +kernel

theorem step9249 : Forces 17 181 11 [1,3,0,0,0,0,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 7 9 13 16 16 ?_
  decide +kernel

theorem step22488 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step22489 : Forces 17 181 12 [1,3,11,0,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step22490 : Forces 17 181 12 [1,3,0,11,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(494,p 0x861418b1cc51931282eaa2414834618830c2),(31,p 0x85d358b18c5172d282a8a239482c518828c2),(123,p 0x85d358b18c5172d282689e31482c518828c2),(31,p 0x85b318b18c5172d282689e31482c518828c2),(370,p 0x85b318b18c51729282689e294824418820c2),(31,p 0x18c6094a489a294a1c318818c2),(31,p 0xc63089a294a1c318818c2)] ?_
  decide +kernel

theorem step42958 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step42959 : Forces 17 181 13 [1,3,12,0,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42960 : Forces 17 181 13 [1,3,0,12,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x430a0c58e628c989417548314418834618830c2),(1,p 0x42e9ac58c628b96941544831431882c518828c2)] ?_
  decide +kernel

theorem step42961 : Forces 17 181 13 [1,3,0,0,11,12,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10005 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(185,p 0x42e9ac58c628b96941320e610728d2c518828c2),(370,p 0xe98c61325281073891c318818c2),(185,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step42962 : Forces 17 181 13 [1,3,0,0,11,0,12,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step42963 : Forces 17 181 13 [1,3,0,0,11,0,0,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step42964 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 9998 [(12,p 0x42835841ab20d51b312832a94629134618830c2),(574,p 0x42835841ab1cd51931282ea90629134618830c2),(49,p 0x42835841ab1cd51931282e990628d2c518828c2),(85,p 0x213dac1ad5992d282a890628d2c518828c2),(196,p 0x1cd69525282268c62891c318818c2),(390,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step42965 : Forces 17 181 13 [1,3,0,0,11,0,0,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x21418b20c51931282ea92629134618830c2),(494,p 0x21398b1ac5172d282a890628d2c518828c2),(864,p 0x18c61525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22491 : Forces 17 181 12 [1,3,0,0,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42959⟩, step42960⟩, True.intro⟩, step42961⟩, step42962⟩, True.intro⟩, step42963⟩, True.intro⟩, True.intro⟩, step42964⟩, step42965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42966 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42967 : Forces 17 181 13 [1,3,12,0,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step42968 : Forces 17 181 13 [1,3,0,12,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(521,p 0x430a0c58e628c98941728e622414834618830c2),(104,p 0x42d98c58c628b96941320e61e314824418820c2),(104,p 0x42d98c58c628b94941320e61e314824418820c2),(104,p 0x42d98c58c628a94941320e61e314824418820c2),(105,p 0x42d98c58c628a94941320e61a314824418820c2),(104,p 0x42c98c58c628a94941120e61a314824418820c2),(104,p 0x1d64c62ca94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step42969 : Forces 17 181 13 [1,3,0,0,12,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(277,p 0x42d98c58c628b94941120e60e728d24418820c2),(139,p 0xe98c61525281073891c318818c2),(139,p 0x3a631825291073891c318818c2),(278,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step42970 : Forces 17 181 13 [1,3,0,0,0,11,12,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step42971 : Forces 17 181 13 [1,3,0,0,0,11,0,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step42972 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 147 [(6,p 0x42835841ab1cd51931282e51cc45134618830c2),(4,p 0x42835841ab1cd51931282e51cc44f34618830c2),(1,p 0xe9ad61529282241cc34924418820c2),(4,p 0x1ad69525282239cc3491c318818c2),(1,p 0x25292239cc2c91c318818c2),(2,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step42973 : Forces 17 181 13 [1,3,0,0,0,11,0,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 10005 [(331,p 0x21418b20c51b31282e59cc4d134618830c2),(55,p 0x21418b1cc5172d282e51cc45134618830c2),(496,p 0x1b318b18c51729282241cc3cd24418820c2),(275,p 0x1b318b18c51729282241cc34b24418820c2),(248,p 0x631825292239cc3491c318818c2)] ?_
  decide +kernel

theorem step22492 : Forces 17 181 12 [1,3,0,0,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42967⟩, step42968⟩, step42969⟩, True.intro⟩, step42970⟩, True.intro⟩, step42971⟩, True.intro⟩, True.intro⟩, step42972⟩, step42973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22493 : Forces 17 181 12 [1,3,0,0,0,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(261,p 0x861418b1cc51931281693954d134618830c2),(197,p 0x861418b1cc519312816939545134618830c2),(130,p 0x861398b1ac5172d2816939344f2c518828c2),(66,p 0x85d358b18c5172d2814939144d2c518828c2),(261,p 0x85b318b18c51729281293913cb24418820c2),(392,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step22494 : Forces 17 181 12 [1,3,0,0,0,0,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 999999 [(2445,p 0x861418b20c51062463105d75533c718838c2),(6866,p 0x861418b1ac50d62463105d54cf3c618830c2),(37410,p 0x861418b1ac50c62463105d54cf34618830c2),(447,p 0x4309ec58c62863125554cf34518828c2),(94,p 0x4309cc58c62863125554cf34518828c2),(447,p 0x4309cc58c628631255344f34518828c2),(2469,p 0x4309ac58c62863125533cf34518828c2),(446,p 0x4309ac58c62863125533cf2c518828c2),(20433,p 0x4309ac58c62863125533cd2c518828c2),(518,p 0x2184c62c63144d33cd24418820c2),(5478,p 0x216cc62c63144d13cb24418820c2),(20363,p 0x10b663164cf3cb24418820c2),(14837,p 0x3663183cf2c91c318818c2)] ?_
  decide +kernel

theorem step22495 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa3262506554d134618830c2),(1,p 0x8506b0835635aa3262505d544f34618830c2),(1,p 0x1d35ac2a525045134b24418820c2),(1,p 0xd6b44a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step22496 : Forces 17 181 12 [1,3,0,0,0,0,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 10005 [(202,p 0x428316418a3262505d74d134618830c2),(167,p 0x428316398a325a505d344f34618830c2),(110,p 0x427b16358a2e5a505d344f2c518828c2),(42,p 0x427b16358a2e5a5055144d2c518828c2),(109,p 0x427316358a2e5a5055144d2c518828c2),(394,p 0x1b318b2e525045134b24418820c2),(286,p 0x318c2a4a5045134b1c318818c2)] ?_
  decide +kernel

theorem step9250 : Forces 17 181 11 [1,3,0,0,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step22488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22489⟩, step22490⟩, step22491⟩, step22492⟩, step22493⟩, True.intro⟩, step22494⟩, True.intro⟩, True.intro⟩, step22495⟩, step22496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
