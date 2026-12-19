import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19273 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,10,0,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19274 : Forces 17 181 12 [1,3,11,0,0,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step38206 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,10,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e626394834618830c2),(4,p 0x86184d5a862d25d728e622394834618830c2),(12,p 0x86174d5a862d25d524e622394834518828c2),(8,p 0x85b64c5a85ad255320e61e294824418820c2),(4,p 0xdb2c96b511447398314a1c318818c2),(2,p 0xdb25ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step38207 : Forces 17 181 13 [1,3,12,11,0,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38208 : Forces 17 181 13 [1,3,0,11,12,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step38209 : Forces 17 181 13 [1,3,0,11,0,6,12,0,8,10,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step38210 : Forces 17 181 13 [1,3,0,11,0,6,0,12,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(459,p 0x430c26ad4316918b41728e626394834618830c2),(97,p 0x430b662d4316916b41528e626394834618830c2),(72,p 0x21759316a16b49320e61e314824418820c2),(386,p 0x21759316a16b49320e61a314824418820c2),(73,p 0x216d9316a16b49320e61a294824418820c2),(48,p 0x36cb25ad4447398314a1c318818c2)] ?_
  decide +kernel

theorem step38211 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,10,12,0,0,9,5,2] [] Required := by
  refine priced 10001 [(145,p 0x430a0c59062873126572ce62641483c718838c2),(290,p 0x430a0c58d628631265728e622394834618830c2),(290,p 0x42d98c58c628631255320e61e314824418820c2),(434,p 0x216cc62c631455120e61e314824418820c2)] ?_
  decide +kernel

theorem step38212 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,10,0,12,0,9,5,2] [] Required := by
  refine priced 10002 [(37,p 0x4283588505a872d26592ce62a49483c718838c2),(19,p 0x4283588505a872d26572ce62641483c718838c2),(130,p 0x42835884d5a862d265728e622394834618830c2),(298,p 0x42835874d5a862d25d528e622394834618830c2),(671,p 0x42735864c5a862d255320e61e314824418820c2),(18,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step38213 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,10,0,0,12,9,5,2] [] Required := by
  refine priced 102 [(6,p 0x2184d5a862d25d728e622394834618830c2),(1,p 0x216cc5a85ad255324e61e314824418820c2),(2,p 0x1d64b5a85ad255324e61e314824418820c2),(1,p 0x1d64b5a85ad255320e61e314824418820c2),(1,p 0x1d64b5a85ad24d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step19275 : Forces 17 181 12 [1,3,0,11,0,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step38206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38207⟩, True.intro⟩, step38208⟩, True.intro⟩, step38209⟩, step38210⟩, True.intro⟩, True.intro⟩, step38211⟩, step38212⟩, step38213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19276 : Forces 17 181 12 [1,3,0,0,11,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(75,p 0x8618505a872d26572ce61472933c718838c2),(261,p 0x86184d5a862d265728e612728f34618830c2),(169,p 0x86184d5a862d25d728e612728f34618830c2),(18,p 0x86184d5a862d25d728e610728f34618830c2),(169,p 0x86174d5a862d25d528e610728f34618830c2),(18,p 0x86174d5a862d25d524e610728f34518828c2),(112,p 0x42cae5ad44cf1ce60e72891c318818c2),(318,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step19277 : Forces 17 181 12 [1,3,0,0,0,6,11,0,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 9998 [(183,p 0x8618505a872d264c41c5a0c5533c718838c2),(92,p 0x8618505a872d264b41c5a0c5513c718838c2),(92,p 0x86174d5a862d25ca41c520c44f34618830c2),(92,p 0x8616cc5a862d254a41c4a0c3cf2c418820c2),(458,p 0x85d64c5a85ad254941c420c3cd24418820c2),(459,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step19278 : Forces 17 181 12 [1,3,0,0,0,6,0,11,8,10,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(500,p 0x86184d5a862d231682e51cc4cf34618830c2),(167,p 0x8616cc5a862d22d682a51cc44d2c518828c2),(166,p 0x42eb262d42d692641cc3cd24418820c2),(167,p 0x42db25ad42d692241cc34b24418820c2),(167,p 0x1b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step19279 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,10,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(129,p 0x861418b20c50e624cae59cc5513c718838c2),(316,p 0x861418b1cc50d624cae59cc4cf34618830c2),(15,p 0x861418b1ac50c624cae51cc4cf34618830c2),(287,p 0x42d98c58c628aa641cc3cd24418820c2),(173,p 0x42d98c58c628aa239cc34d24418820c2),(100,p 0x1d64c62c99e39cc34b24418820c2),(244,p 0x6cc63089e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38214 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,10,0,11,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38215 : Forces 17 181 13 [1,3,12,0,0,6,0,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38216 : Forces 17 181 13 [1,3,0,12,0,6,0,0,8,10,0,11,0,9,5,2] [] Required := by
  refine priced 10006 [(78,p 0x4283588505a872d26592ce62a41483c718838c2),(155,p 0x4283587cd5a862d265528e622394834618830c2),(232,p 0x42835874d5a862d25d528e622394834618830c2),(698,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step38217 : Forces 17 181 13 [1,3,0,0,12,6,0,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step38218 : Forces 17 181 13 [1,3,0,0,0,6,12,0,8,10,0,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step38219 : Forces 17 181 13 [1,3,0,0,0,6,0,12,8,10,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(288,p 0x42835884d5a862d231682e51cc4cf34618830c2),(124,p 0x4283587cd5a862d231682a51cc4cf34618830c2),(123,p 0x42835874d5a862d231682a51cc44d34618830c2),(206,p 0x4283586cc5a862d22d682a51cc44d2c518828c2),(247,p 0x2139ac3262d42d692641cc34b24418820c2),(82,p 0x1ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38220 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,10,12,11,0,9,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38221 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,10,0,11,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19280 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38215⟩, step38216⟩, step38217⟩, True.intro⟩, step38218⟩, step38219⟩, True.intro⟩, True.intro⟩, step38220⟩, True.intro⟩, step38221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19281 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,10,0,0,11,9,5,2] [] Required := by
  refine priced 10002 [(43,p 0x4309ab50c5a4cae51cc4cf34618830c2),(472,p 0x4309ab50c5a4bae51cc44f34618830c2),(86,p 0x42e9ab50c5a4baa49cc44f34518828c2),(343,p 0x3ac96b50b5a4aa641cc3cd24418820c2),(215,p 0x3ac96b50b5a49a239cc3491c318818c2),(86,p 0x195cb5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8069 : Forces 17 181 11 [1,3,0,0,0,6,0,0,8,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19274⟩, step19275⟩, step19276⟩, True.intro⟩, step19277⟩, step19278⟩, True.intro⟩, True.intro⟩, step19279⟩, step19280⟩, step19281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19282 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,10,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19283 : Forces 17 181 12 [1,3,11,0,0,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step38222 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,10,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step38223 : Forces 17 181 13 [1,3,12,11,0,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38224 : Forces 17 181 13 [1,3,0,11,12,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x430a0c5a1354932b96730a39441c83c718838c2),(14006,p 0x430a0c59b314932b94730939439c834618830c2),(16807,p 0x430a0c59b314932a94730839439c834618830c2),(8403,p 0x430a0c59b31492ea94730839439c834618830c2),(11205,p 0x4309ec59b31492ea94730839439c834618830c2),(2801,p 0x217cc62cc96a4954c939839ca24418820c2),(1400,p 0x2174c62cc96a4954c839839ca24418820c2),(30813,p 0x216cc62cc96a4954c839839ca24418820c2),(4201,p 0xfb663165ca5249a241cc24318818c2),(4202,p 0x36631854a52489e39cc1c318818c2),(9804,p 0xd98c60a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step61032 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,10,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61033 : Forces 17 181 14 [1,3,13,11,0,6,12,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61034 : Forces 17 181 14 [1,3,0,11,13,6,12,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2185062d09aa4992d0716830a41442083c718838c2),(14006,p 0x10c283166cc524c96838a4184a0a34618830c2),(16807,p 0x10c283166cc524c94838a418420a34618830c2),(8403,p 0x10c283166cc524b94838a418420a34618830c2),(11205,p 0x10c27b166cc524b94838a418420a34618830c2),(2801,p 0x85f318b325a9254941c4a0c24418820c2),(1400,p 0x85d318b325a9254941c420c24418820c2),(30813,p 0x85b318b325a9254941c420c24418820c2),(4201,p 0x7db318b2e52924c841c420c24318818c2),(4202,p 0x36631854a52442101c318818c2),(9804,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step61035 : Forces 17 181 14 [1,3,0,11,0,6,12,13,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2185062cd98a48c5205a8e294626394834618830c2),(318,p 0x2185062cd98a48b5205a8e294622394834618830c2),(317,p 0x85b318b325a9229481e294824418820c2),(159,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step61036 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,13,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(303,p 0x2185062c83143989325a0e2d062641483c718838c2),(758,p 0x10b66316318a2a4a0e21061e314824418820c2),(151,p 0x10b66316318a26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step97237 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,0,10,13,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97238 : Forces 17 181 16 [1,3,15,11,0,6,12,0,8,0,10,13,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97239 : Forces 17 181 16 [1,3,0,11,15,6,12,0,8,0,10,13,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97240 : Forces 17 181 16 [1,3,0,11,0,6,12,15,8,0,10,13,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step97241 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,15,10,13,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step97242 : Forces 17 181 16 [1,3,0,11,0,6,12,0,8,0,10,13,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77761 : Forces 17 181 15 [1,3,0,11,0,6,12,0,8,0,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step97237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97238⟩, True.intro⟩, step97239⟩, True.intro⟩, True.intro⟩, step97240⟩, True.intro⟩, step97241⟩, True.intro⟩, True.intro⟩, step97242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61037 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,10,13,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77761
  decide +kernel

theorem step61038 : Forces 17 181 14 [1,3,0,11,0,6,12,0,8,0,10,0,13,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290622394834618830c2),(333,p 0xd98c5992d492a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step38225 : Forces 17 181 13 [1,3,0,11,0,6,12,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61033⟩, True.intro⟩, step61034⟩, True.intro⟩, True.intro⟩, step61035⟩, True.intro⟩, step61036⟩, True.intro⟩, step61037⟩, step61038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38226 : Forces 17 181 13 [1,3,0,11,0,6,0,12,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c59b314918a41728e626394834618830c2),(555,p 0x42d98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step38227 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,12,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(145,p 0x430a0c59062873126572ce62641483c718838c2),(290,p 0x430a0c58d628631265728e622394834618830c2),(290,p 0x42d98c58c628631255320e61e314824418820c2),(434,p 0x216cc62c631455120e61e314824418820c2)] ?_
  decide +kernel

theorem step61039 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,0,10,12,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step61040 : Forces 17 181 14 [1,3,13,11,0,6,0,0,8,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61041 : Forces 17 181 14 [1,3,0,11,13,6,0,0,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac20d5a1354932b96730a39441c83c718838c2),(14006,p 0x2141ac20d59b314932b94730939439c834618830c2),(16807,p 0x2141ac20d59b314932a94730839439c834618830c2),(8403,p 0x2141ac20d59b31492ea94730839439c834618830c2),(11205,p 0x2141ac1ed59b31492ea94730839439c834618830c2),(2801,p 0x84f6b0c96a4954c939839ca24418820c2),(1400,p 0x84e6b0c96a4954c839839ca24418820c2),(30813,p 0x84d6b0c96a4954c839839ca24418820c2),(4201,p 0x3e6b585ca5249a241cc24318818c2),(4202,p 0x6b5a54a52489e39cc1c318818c2),(9804,p 0x1ad68a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step97243 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,0,10,12,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97244 : Forces 17 181 16 [1,3,15,11,0,6,13,0,8,0,10,12,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step97245 : Forces 17 181 16 [1,3,0,11,15,6,13,0,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97246 : Forces 17 181 16 [1,3,0,11,0,6,13,15,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step151695 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,15,10,12,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step170811 : Forces 17 181 19 [1,3,17,11,0,6,13,0,8,15,10,12,0,9,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step170812 : Forces 17 181 19 [1,3,17,11,18,6,13,0,8,15,10,12,0,9,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step170813 : Forces 17 181 19 [1,3,17,11,0,6,13,18,8,15,10,12,0,9,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step170814 : Forces 17 181 19 [1,3,17,11,0,6,13,0,8,15,10,12,18,9,5,2] [] Required := by
  refine collision 0 4 12 15 32 ?_
  decide +kernel

theorem step151696 : Forces 17 181 18 [1,3,17,11,0,6,13,0,8,15,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step170811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170812⟩, True.intro⟩, True.intro⟩, step170813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151697 : Forces 17 181 18 [1,3,0,11,17,6,13,0,8,15,10,12,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step151698 : Forces 17 181 18 [1,3,0,11,0,6,13,17,8,15,10,12,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step151699 : Forces 17 181 18 [1,3,0,11,0,6,13,0,8,15,10,12,17,9,5,2] [] Required := by
  refine collision 8 11 12 16 33 ?_
  decide +kernel

theorem step122635 : Forces 17 181 17 [1,3,0,11,0,6,13,0,8,15,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step151695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151696⟩, True.intro⟩, step151697⟩, True.intro⟩, True.intro⟩, step151698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97247 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,15,10,12,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step122635
  decide +kernel

theorem step97248 : Forces 17 181 16 [1,3,0,11,0,6,13,0,8,0,10,12,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77762 : Forces 17 181 15 [1,3,0,11,0,6,13,0,8,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step97243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97244⟩, True.intro⟩, step97245⟩, True.intro⟩, True.intro⟩, step97246⟩, True.intro⟩, step97247⟩, True.intro⟩, True.intro⟩, step97248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61042 : Forces 17 181 14 [1,3,0,11,0,6,13,0,8,0,10,12,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77762
  decide +kernel

theorem step61043 : Forces 17 181 14 [1,3,0,11,0,6,0,13,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 9998 [(569,p 0x2141ac20d59b314918a41728e626394834618830c2),(81,p 0x2141ac20d59b314918a41528e622394834618830c2),(177,p 0x2139ac1ad5992d4914a41324e61a314824418820c2),(40,p 0x7cd6b0b94a49320e61a294824418820c2),(149,p 0x35ad2e5292447398294a24418820c2)] ?_
  decide +kernel

theorem step61044 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,13,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d6106ac6b5465528e622394834618830c2),(555,p 0x426b5855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step61045 : Forces 17 181 14 [1,3,0,11,0,6,0,0,8,0,10,12,13,9,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step38228 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step61039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61040⟩, True.intro⟩, step61041⟩, True.intro⟩, step61042⟩, step61043⟩, True.intro⟩, step61044⟩, True.intro⟩, True.intro⟩, step61045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38229 : Forces 17 181 13 [1,3,0,11,0,6,0,0,8,0,10,0,12,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1b318b325a9255320e61e294824418820c2)] ?_
  decide +kernel

theorem step19284 : Forces 17 181 12 [1,3,0,11,0,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step38222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38223⟩, True.intro⟩, step38224⟩, True.intro⟩, step38225⟩, step38226⟩, True.intro⟩, step38227⟩, True.intro⟩, step38228⟩, step38229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19285 : Forces 17 181 12 [1,3,0,0,11,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(99,p 0x861418b36629265728e612728f3c618830c2),(286,p 0x861418b36629265728e612728f34618830c2),(99,p 0x861418b3662925d728e612728f34618830c2),(211,p 0x861418b3662925d728e610728f34618830c2),(62,p 0x85b318b2e5a9255320e60e728d24418820c2),(25,p 0x759318b2e5a924d11ce60e728d24418820c2),(260,p 0xe98c61729492278e73091c318818c2),(87,p 0xd98c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step38230 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,10,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step38231 : Forces 17 181 13 [1,3,12,0,0,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step61046 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,10,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61047 : Forces 17 181 14 [1,3,13,12,0,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61048 : Forces 17 181 14 [1,3,0,12,13,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2185062d09aa4992d0716830a41442083c718838c2),(14006,p 0x10c283166cc524c96838a4184a0a34618830c2),(16807,p 0x10c283166cc524c94838a418420a34618830c2),(8403,p 0x10c283166cc524b94838a418420a34618830c2),(11205,p 0x10c27b166cc524b94838a418420a34618830c2),(2801,p 0x85f318b325a9254941c4a0c24418820c2),(1400,p 0x85d318b325a9254941c420c24418820c2),(30813,p 0x85b318b325a9254941c420c24418820c2),(4201,p 0x7db318b2e52924c841c420c24318818c2),(4202,p 0x36631854a52442101c318818c2),(9804,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step61049 : Forces 17 181 14 [1,3,0,12,0,6,11,13,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2185062cd98a48c5205a8e294626394834618830c2),(318,p 0x2185062cd98a48b5205a8e294622394834618830c2),(317,p 0x85b318b325a9229481e294824418820c2),(159,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step61050 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,13,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(303,p 0x2185062c83143989325a0e2d062641483c718838c2),(758,p 0x10b66316318a2a4a0e21061e314824418820c2),(151,p 0x10b66316318a26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step97249 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,0,10,13,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97250 : Forces 17 181 16 [1,3,15,12,0,6,11,0,8,0,10,13,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step97251 : Forces 17 181 16 [1,3,0,12,15,6,11,0,8,0,10,13,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97252 : Forces 17 181 16 [1,3,0,12,0,6,11,15,8,0,10,13,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step97253 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,15,10,13,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step97254 : Forces 17 181 16 [1,3,0,12,0,6,11,0,8,0,10,13,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77763 : Forces 17 181 15 [1,3,0,12,0,6,11,0,8,0,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step97249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97250⟩, True.intro⟩, step97251⟩, True.intro⟩, True.intro⟩, step97252⟩, True.intro⟩, step97253⟩, True.intro⟩, True.intro⟩, step97254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61051 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,10,13,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77763
  decide +kernel

theorem step61052 : Forces 17 181 14 [1,3,0,12,0,6,11,0,8,0,10,0,13,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290622394834618830c2),(333,p 0xd98c5992d492a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step38232 : Forces 17 181 13 [1,3,0,12,0,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step61046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61047⟩, True.intro⟩, step61048⟩, True.intro⟩, True.intro⟩, step61049⟩, True.intro⟩, step61050⟩, True.intro⟩, step61051⟩, step61052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38233 : Forces 17 181 13 [1,3,0,0,12,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 9998 [(110,p 0x430a0c5a13949325a0e2d061682933c718838c2),(110,p 0x430a0c59f35492e5a0e2d061482913c718838c2),(439,p 0x430a0c59b31492e5a0e290612828f34618830c2),(440,p 0x366318294a1084091c318818c2),(110,p 0x1ad68a52818c6)] ?_
  decide +kernel

theorem step38234 : Forces 17 181 13 [1,3,0,0,0,6,11,12,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 9999 [(317,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(318,p 0x430a0c59b314916a40b51c528c44f34618830c2),(317,p 0x10b6631664b52452903cb24418820c2),(159,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step38235 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,12,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c590628731264b41c5a0c5513c718838c2),(416,p 0x216cc62c631454941c420c3cb24418820c2),(417,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step61053 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,0,10,12,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step61054 : Forces 17 181 14 [1,3,13,0,0,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97255 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,0,10,12,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97256 : Forces 17 181 16 [1,3,15,13,0,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step97257 : Forces 17 181 16 [1,3,0,13,15,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step97258 : Forces 17 181 16 [1,3,0,13,0,6,11,15,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97259 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,15,10,12,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(2,p 0x10a0d6106ac735435a9325a0e2d0626394834618830c2),(2,p 0x8506b0835635aa325a0e290626394834618830c2),(7,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step97260 : Forces 17 181 16 [1,3,0,13,0,6,11,0,8,0,10,12,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77764 : Forces 17 181 15 [1,3,0,13,0,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step97255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97256⟩, True.intro⟩, step97257⟩, True.intro⟩, True.intro⟩, step97258⟩, True.intro⟩, step97259⟩, True.intro⟩, True.intro⟩, step97260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61055 : Forces 17 181 14 [1,3,0,13,0,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77764
  decide +kernel

theorem step61056 : Forces 17 181 14 [1,3,0,0,13,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 10001 [(81,p 0x2141ac20d5a13949325a0e29061482913c718838c2),(20,p 0x2141ac20d59b3149325a0e29061282913c718838c2),(296,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(21,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(289,p 0x2141ac20d59b31492e520e250612828f34618830c2),(404,p 0x6b5a5ca52489083891c318818c2)] ?_
  decide +kernel

theorem step61057 : Forces 17 181 14 [1,3,0,0,0,6,11,13,8,0,10,12,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(1,p 0x426b5864b52452903cb24418820c2),(1,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step61058 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,13,10,12,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x2141ac20d5906a883526cc41c620c4d13c718838c2),(385,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(128,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(641,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step61059 : Forces 17 181 14 [1,3,0,0,0,6,11,0,8,0,10,12,13,9,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step38236 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step61053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61054⟩, step61055⟩, step61056⟩, True.intro⟩, True.intro⟩, step61057⟩, True.intro⟩, step61058⟩, True.intro⟩, True.intro⟩, step61059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38237 : Forces 17 181 13 [1,3,0,0,0,6,11,0,8,0,10,0,12,9,5,2] [] Required := by
  refine priced 99 [(6,p 0x21418b3662925cb41c520c44f34618830c2),(2,p 0x1d358b325a9254941c4a0c3cd24418820c2),(1,p 0x1b318b2e5a924c941c4a0c3cd24418820c2),(1,p 0xc98c5972d4926420e3491c318818c2),(2,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step19286 : Forces 17 181 12 [1,3,0,0,0,6,11,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step38230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38231⟩, step38232⟩, step38233⟩, True.intro⟩, True.intro⟩, step38234⟩, True.intro⟩, step38235⟩, True.intro⟩, step38236⟩, step38237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19287 : Forces 17 181 12 [1,3,0,0,0,6,0,11,8,0,10,0,0,9,5,2] [] Required := by
  refine priced 294 [(16,p 0x861418b36629231482e51cc4cf34618830c2),(5,p 0x85f358b325a922d482649cc3cd2c418820c2),(1,p 0x85b318b325a9229482649cc3cd2c418820c2),(2,p 0x85b318b325a9229482641cc3cd24418820c2),(2,p 0x85b318b325a9229482641cc3cb24418820c2),(1,p 0x85b318b2e5a9229482641cc3cb24418820c2),(2,p 0x85b318b2e5a9229482241cc34b24418820c2),(6,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step19288 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,11,10,0,0,9,5,2] [] Required := by
  refine priced 10000 [(61,p 0x861418b1ec50d624cae59cc4d13c718838c2),(363,p 0x861418b1cc50d624cae51cc4cf34618830c2),(515,p 0x42d98c58c628aa641cc3cd24418820c2),(152,p 0x42d98c58c628aa239cc3cd24418820c2),(242,p 0x1b64c62c89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38238 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,0,10,11,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38239 : Forces 17 181 13 [1,3,12,0,0,6,0,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step38240 : Forces 17 181 13 [1,3,0,12,0,6,0,0,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 9999 [(641,p 0x42835841ab36629265728e622394834618830c2),(128,p 0x42835841ab3662925d528e622394834618830c2),(257,p 0xa52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step38241 : Forces 17 181 13 [1,3,0,0,12,6,0,0,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x42835841ab36629265728e612728f34618830c2),(494,p 0x42835841ab3662925d728e610728f34618830c2),(247,p 0x1ad69729492288e73091c318818c2),(123,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step61060 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,0,10,11,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step61061 : Forces 17 181 14 [1,3,13,0,0,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97261 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,0,10,11,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97262 : Forces 17 181 16 [1,3,15,13,0,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97263 : Forces 17 181 16 [1,3,0,13,15,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step97264 : Forces 17 181 16 [1,3,0,13,0,6,12,15,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step97265 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,15,10,11,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(2,p 0x10a0d6106ac735435a9325a0e2d0626394834618830c2),(2,p 0x8506b0835635aa325a0e290626394834618830c2),(7,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step97266 : Forces 17 181 16 [1,3,0,13,0,6,12,0,8,0,10,11,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step77765 : Forces 17 181 15 [1,3,0,13,0,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step97261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97262⟩, True.intro⟩, step97263⟩, True.intro⟩, True.intro⟩, step97264⟩, True.intro⟩, step97265⟩, True.intro⟩, True.intro⟩, step97266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61062 : Forces 17 181 14 [1,3,0,13,0,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step77765
  decide +kernel

theorem step61063 : Forces 17 181 14 [1,3,0,0,13,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10001 [(81,p 0x2141ac20d5a13949325a0e29061482913c718838c2),(20,p 0x2141ac20d59b3149325a0e29061282913c718838c2),(296,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(21,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(289,p 0x2141ac20d59b31492e520e250612828f34618830c2),(404,p 0x6b5a5ca52489083891c318818c2)] ?_
  decide +kernel

theorem step61064 : Forces 17 181 14 [1,3,0,0,0,6,12,13,8,0,10,11,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step61065 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,13,10,11,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step61066 : Forces 17 181 14 [1,3,0,0,0,6,12,0,8,0,10,11,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step38242 : Forces 17 181 13 [1,3,0,0,0,6,12,0,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step61060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61061⟩, step61062⟩, step61063⟩, True.intro⟩, True.intro⟩, step61064⟩, True.intro⟩, step61065⟩, True.intro⟩, True.intro⟩, step61066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38243 : Forces 17 181 13 [1,3,0,0,0,6,0,12,8,0,10,11,0,9,5,2] [] Required := by
  refine priced 10002 [(602,p 0x42835841ab36629231482e51cc4cf34618830c2),(69,p 0x42835839ab325a9229482649cc3cd24418820c2),(232,p 0x2135ac325a9229482641cc3cb24418820c2),(23,p 0x6b5a5ca52439ce2c91c318818c2),(278,p 0x1ad68a52839ce2c91c318818c2),(23,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step38244 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,12,10,11,0,9,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38245 : Forces 17 181 13 [1,3,0,0,0,6,0,0,8,0,10,11,12,9,5,2] [] Required := by
  refine collision 10 12 12 14 21 ?_
  decide +kernel

theorem step19289 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38239⟩, step38240⟩, step38241⟩, True.intro⟩, step38242⟩, step38243⟩, True.intro⟩, step38244⟩, True.intro⟩, True.intro⟩, step38245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19290 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,10,0,11,9,5,2] [] Required := by
  refine priced 10004 [(494,p 0x4283166cd524bae51cc4cf34618830c2),(62,p 0x4283166cc524baa51cc4cf34618830c2),(61,p 0x3a6b1664b524aa641cc3cd24418820c2),(124,p 0x3a6b165cb524aa641cc3cd24418820c2),(61,p 0x3a6b165cb524aa641cc3cb24418820c2),(62,p 0x3663165cb524aa641cc3cb24418820c2),(185,p 0x3663165cb524aa239cc34b24418820c2),(124,p 0x3263165ca5248a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8070 : Forces 17 181 11 [1,3,0,0,0,6,0,0,8,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step19282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19283⟩, step19284⟩, step19285⟩, True.intro⟩, step19286⟩, step19287⟩, True.intro⟩, step19288⟩, True.intro⟩, step19289⟩, step19290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19291 : Forces 17 181 12 [1,3,0,0,0,6,0,0,8,0,0,10,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19292 : Forces 17 181 12 [1,3,11,0,0,6,0,0,8,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

end Pure17L181
