import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89242 : Forces 17 181 15 [1,3,0,12,0,10,0,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89243 : Forces 17 181 15 [1,3,14,12,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step89244 : Forces 17 181 15 [1,3,0,12,14,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x430a0c59b31492eb94730939439c834618830c2),(277,p 0x4309cc59931492ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step111166 : Forces 17 181 16 [1,3,0,12,0,10,14,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111167 : Forces 17 181 16 [1,3,15,12,0,10,14,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step140393 : Forces 17 181 17 [1,3,0,12,15,10,14,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140394 : Forces 17 181 17 [1,3,16,12,15,10,14,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(313,p 0x10c2831664c524b948389418420a),(937,p 0x85b318b325a9254941c420c),(312,p 0x42d98c5992d49264a0e)] ?_
  decide +kernel

theorem step140395 : Forces 17 181 17 [1,3,0,12,15,10,14,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140396 : Forces 17 181 17 [1,3,0,12,15,10,14,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step140397 : Forces 17 181 17 [1,3,0,12,15,10,14,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step140398 : Forces 17 181 17 [1,3,0,12,15,10,14,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step111168 : Forces 17 181 16 [1,3,0,12,15,10,14,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140395⟩, True.intro⟩, step140396⟩, True.intro⟩, step140397⟩, step140398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140399 : Forces 17 181 17 [1,3,0,12,0,10,14,15,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step140400 : Forces 17 181 17 [1,3,16,12,0,10,14,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(263,p 0x861418b3262922d4814a3911ca40c51862883142),(1053,p 0x85b318b2e5a9229481a3148),(789,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step140401 : Forces 17 181 17 [1,3,0,12,16,10,14,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step140402 : Forces 17 181 17 [1,3,0,12,0,10,14,15,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step163789 : Forces 17 181 18 [1,3,0,12,0,10,14,15,8,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163790 : Forces 17 181 18 [1,3,17,12,0,10,14,15,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step163791 : Forces 17 181 18 [1,3,0,12,17,10,14,15,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step163792 : Forces 17 181 18 [1,3,0,12,0,10,14,15,8,17,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163793 : Forces 17 181 18 [1,3,0,12,0,10,14,15,8,0,9,16,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step140403 : Forces 17 181 17 [1,3,0,12,0,10,14,15,8,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163790⟩, True.intro⟩, step163791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163792⟩, True.intro⟩, True.intro⟩, step163793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140404 : Forces 17 181 17 [1,3,0,12,0,10,14,15,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111169 : Forces 17 181 16 [1,3,0,12,0,10,14,15,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140400⟩, True.intro⟩, step140401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140402⟩, True.intro⟩, step140403⟩, step140404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111170 : Forces 17 181 16 [1,3,0,12,0,10,14,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step111171 : Forces 17 181 16 [1,3,0,12,0,10,14,0,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step111172 : Forces 17 181 16 [1,3,0,12,0,10,14,0,8,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89245 : Forces 17 181 15 [1,3,0,12,0,10,14,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111167⟩, True.intro⟩, step111168⟩, True.intro⟩, True.intro⟩, step111169⟩, True.intro⟩, step111170⟩, True.intro⟩, step111171⟩, step111172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111173 : Forces 17 181 16 [1,3,0,12,0,10,0,14,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step111174 : Forces 17 181 16 [1,3,15,12,0,10,0,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step111175 : Forces 17 181 16 [1,3,0,12,15,10,0,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(507,p 0x2185062cd98a48c520b94730939439c834618830c2),(145,p 0x2184f62cc98a48b520a92730839439c834618830c2),(290,p 0x10b6631664b52452904c839839ca24418820c2),(72,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step140405 : Forces 17 181 17 [1,3,0,12,0,10,15,14,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step140406 : Forces 17 181 17 [1,3,16,12,0,10,15,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(263,p 0x861418b3262922d4814a3911ca40c51862883142),(1053,p 0x85b318b2e5a9229481a3148),(789,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step140407 : Forces 17 181 17 [1,3,0,12,16,10,15,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step140408 : Forces 17 181 17 [1,3,0,12,0,10,15,14,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140409 : Forces 17 181 17 [1,3,0,12,0,10,15,14,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140410 : Forces 17 181 17 [1,3,0,12,0,10,15,14,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111176 : Forces 17 181 16 [1,3,0,12,0,10,15,14,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140406⟩, True.intro⟩, step140407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140408⟩, True.intro⟩, step140409⟩, step140410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111177 : Forces 17 181 16 [1,3,0,12,0,10,0,14,8,15,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step140411 : Forces 17 181 17 [1,3,0,12,0,10,0,14,8,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step140412 : Forces 17 181 17 [1,3,16,12,0,10,0,14,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520992730f18a40a51852882942),(2,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step140413 : Forces 17 181 17 [1,3,0,12,16,10,0,14,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step163794 : Forces 17 181 18 [1,3,0,12,0,10,16,14,8,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174400 : Forces 17 181 19 [1,3,17,12,0,10,16,14,8,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174401 : Forces 17 181 19 [1,3,17,12,18,10,16,14,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step174402 : Forces 17 181 19 [1,3,17,12,0,10,16,14,8,18,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step174403 : Forces 17 181 19 [1,3,17,12,0,10,16,14,8,0,9,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step163795 : Forces 17 181 18 [1,3,17,12,0,10,16,14,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174402⟩, True.intro⟩, True.intro⟩, step174403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163796 : Forces 17 181 18 [1,3,0,12,17,10,16,14,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step163797 : Forces 17 181 18 [1,3,0,12,0,10,16,14,8,17,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step163798 : Forces 17 181 18 [1,3,0,12,0,10,16,14,8,0,9,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step140414 : Forces 17 181 17 [1,3,0,12,0,10,16,14,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163795⟩, True.intro⟩, step163796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163797⟩, True.intro⟩, True.intro⟩, step163798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140415 : Forces 17 181 17 [1,3,0,12,0,10,0,14,8,16,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step140416 : Forces 17 181 17 [1,3,0,12,0,10,0,14,8,0,9,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step111178 : Forces 17 181 16 [1,3,0,12,0,10,0,14,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140412⟩, True.intro⟩, step140413⟩, True.intro⟩, step140414⟩, True.intro⟩, True.intro⟩, step140415⟩, True.intro⟩, True.intro⟩, step140416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111179 : Forces 17 181 16 [1,3,0,12,0,10,0,14,8,0,9,0,15,6,5,2] [] Required := by
  refine priced 102 [(3,p 0x10a0c59b314918a41728e626394834618830c2),(3,p 0x10a0c59b314916a41728e622394834618830c2),(1,p 0x109cc5992d4916a41324e61e314824418820c2),(4,p 0xd98c5972d4914a4111ce61a314824418820c2)] ?_
  decide +kernel

theorem step89246 : Forces 17 181 15 [1,3,0,12,0,10,0,14,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111174⟩, True.intro⟩, step111175⟩, True.intro⟩, step111176⟩, True.intro⟩, True.intro⟩, step111177⟩, True.intro⟩, step111178⟩, step111179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111180 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step111181 : Forces 17 181 16 [1,3,15,12,0,10,0,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step140417 : Forces 17 181 17 [1,3,0,12,15,10,0,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318932b94730939439c834618830c2),(4,p 0x2185062c6b1431892eb94730839439c834618830c2),(12,p 0x2184e62c6b1431892ea92730839439c834518828c2),(8,p 0x85b318b18c5154c839839ca24418820c2),(4,p 0x1b64c62c8a239cc1c318818c2),(2,p 0x1b318c2239ce1c318818c2)] ?_
  decide +kernel

theorem step140418 : Forces 17 181 17 [1,3,16,12,15,10,0,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step163799 : Forces 17 181 18 [1,3,0,12,15,10,16,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163800 : Forces 17 181 18 [1,3,17,12,15,10,16,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x10b66316318a2a4a0e)] ?_
  decide +kernel

theorem step163801 : Forces 17 181 18 [1,3,0,12,15,10,16,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163802 : Forces 17 181 18 [1,3,0,12,15,10,16,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step163803 : Forces 17 181 18 [1,3,0,12,15,10,16,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140419 : Forces 17 181 17 [1,3,0,12,15,10,16,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163802⟩, step163803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140420 : Forces 17 181 17 [1,3,0,12,15,10,0,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10c28316358a18c48c620b94730939439c834618830c2),(333,p 0x859318b2239cc24418820c2)] ?_
  decide +kernel

theorem step140421 : Forces 17 181 17 [1,3,0,12,15,10,0,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step140422 : Forces 17 181 17 [1,3,0,12,15,10,0,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step111182 : Forces 17 181 16 [1,3,0,12,15,10,0,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140419⟩, step140420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140421⟩, step140422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140423 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140424 : Forces 17 181 17 [1,3,16,12,0,10,15,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step163804 : Forces 17 181 18 [1,3,0,12,16,10,15,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163805 : Forces 17 181 18 [1,3,17,12,16,10,15,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x10b66316318a2a4a0e)] ?_
  decide +kernel

theorem step163806 : Forces 17 181 18 [1,3,0,12,16,10,15,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163807 : Forces 17 181 18 [1,3,0,12,16,10,15,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163808 : Forces 17 181 18 [1,3,0,12,16,10,15,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step140425 : Forces 17 181 17 [1,3,0,12,16,10,15,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163807⟩, step163808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140426 : Forces 17 181 17 [1,3,0,12,0,10,15,16,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step140427 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140428 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111183 : Forces 17 181 16 [1,3,0,12,0,10,15,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140424⟩, True.intro⟩, step140425⟩, True.intro⟩, True.intro⟩, step140426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140427⟩, step140428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111184 : Forces 17 181 16 [1,3,0,12,0,10,0,15,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step140429 : Forces 17 181 17 [1,3,0,12,0,10,0,0,8,14,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step140430 : Forces 17 181 17 [1,3,16,12,0,10,0,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step140431 : Forces 17 181 17 [1,3,0,12,16,10,0,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step163809 : Forces 17 181 18 [1,3,0,12,0,10,16,0,8,14,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163810 : Forces 17 181 18 [1,3,17,12,0,10,16,0,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x20d69321071a2948),(1666,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step174404 : Forces 17 181 19 [1,3,0,12,17,10,16,0,8,14,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174405 : Forces 17 181 19 [1,3,18,12,17,10,16,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174406 : Forces 17 181 19 [1,3,0,12,17,10,16,18,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step174407 : Forces 17 181 19 [1,3,0,12,17,10,16,0,8,14,9,15,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163811 : Forces 17 181 18 [1,3,0,12,17,10,16,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174408 : Forces 17 181 19 [1,3,0,12,0,10,16,17,8,14,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174409 : Forces 17 181 19 [1,3,18,12,0,10,16,17,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step177278 : Forces 17 181 20 [1,3,0,12,18,10,16,17,8,14,9,15,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177279 : Forces 17 181 20 [1,3,19,12,18,10,16,17,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step177280 : Forces 17 181 20 [1,3,0,12,18,10,16,17,8,14,9,15,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step174410 : Forces 17 181 19 [1,3,0,12,18,10,16,17,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174411 : Forces 17 181 19 [1,3,0,12,0,10,16,17,8,14,9,15,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163812 : Forces 17 181 18 [1,3,0,12,0,10,16,17,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174409⟩, True.intro⟩, step174410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163813 : Forces 17 181 18 [1,3,0,12,0,10,16,0,8,14,9,15,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140432 : Forces 17 181 17 [1,3,0,12,0,10,16,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163810⟩, True.intro⟩, step163811⟩, True.intro⟩, True.intro⟩, step163812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140433 : Forces 17 181 17 [1,3,0,12,0,10,0,16,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140434 : Forces 17 181 17 [1,3,0,12,0,10,0,0,8,14,9,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111185 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140430⟩, True.intro⟩, step140431⟩, True.intro⟩, step140432⟩, step140433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111186 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,14,9,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c59062873126572ce626414834618830c2),(1000,p 0x3663165511ce61a314824418820c2),(667,p 0x631844739c294a)] ?_
  decide +kernel

theorem step89247 : Forces 17 181 15 [1,3,0,12,0,10,0,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111181⟩, True.intro⟩, step111182⟩, True.intro⟩, step111183⟩, step111184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111185⟩, step111186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111187 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step111188 : Forces 17 181 16 [1,3,15,12,0,10,0,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step111189 : Forces 17 181 16 [1,3,0,12,15,10,0,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141ac20d59b314932b94730939439c834618830c2),(263,p 0x2141ac20d59931492ea92730839439c834618830c2),(527,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step140435 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140436 : Forces 17 181 17 [1,3,16,12,0,10,15,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step140437 : Forces 17 181 17 [1,3,0,12,16,10,15,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 9998 [(577,p 0x8506b083566cc524c96838a4184a0a34618830c2),(192,p 0x8506b083566cc524b948389418420a34618830c2),(577,p 0xa52818c6)] ?_
  decide +kernel

theorem step163814 : Forces 17 181 18 [1,3,0,12,0,10,15,16,8,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174412 : Forces 17 181 19 [1,3,17,12,0,10,15,16,8,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174413 : Forces 17 181 19 [1,3,17,12,18,10,15,16,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d6106acc98a48b520528e)] ?_
  decide +kernel

theorem step174414 : Forces 17 181 19 [1,3,17,12,0,10,15,16,8,18,9,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step174415 : Forces 17 181 19 [1,3,17,12,0,10,15,16,8,0,9,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step163815 : Forces 17 181 18 [1,3,17,12,0,10,15,16,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174414⟩, True.intro⟩, True.intro⟩, step174415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163816 : Forces 17 181 18 [1,3,0,12,17,10,15,16,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step163817 : Forces 17 181 18 [1,3,0,12,0,10,15,16,8,17,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step163818 : Forces 17 181 18 [1,3,0,12,0,10,15,16,8,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step140438 : Forces 17 181 17 [1,3,0,12,0,10,15,16,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163815⟩, True.intro⟩, step163816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163817⟩, True.intro⟩, True.intro⟩, step163818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140439 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,16,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140440 : Forces 17 181 17 [1,3,0,12,0,10,15,0,8,0,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111190 : Forces 17 181 16 [1,3,0,12,0,10,15,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140436⟩, True.intro⟩, step140437⟩, True.intro⟩, True.intro⟩, step140438⟩, True.intro⟩, step140439⟩, True.intro⟩, True.intro⟩, step140440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111191 : Forces 17 181 16 [1,3,0,12,0,10,0,15,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step111192 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,15,9,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step111193 : Forces 17 181 16 [1,3,0,12,0,10,0,0,8,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89248 : Forces 17 181 15 [1,3,0,12,0,10,0,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111188⟩, True.intro⟩, step111189⟩, True.intro⟩, step111190⟩, step111191⟩, True.intro⟩, step111192⟩, True.intro⟩, True.intro⟩, step111193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89249 : Forces 17 181 15 [1,3,0,12,0,10,0,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1d318b2e5a9255320e61a314824418820c2),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step71534 : Forces 17 181 14 [1,3,0,12,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89243⟩, True.intro⟩, step89244⟩, True.intro⟩, step89245⟩, step89246⟩, True.intro⟩, step89247⟩, True.intro⟩, step89248⟩, step89249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53137 : Forces 17 181 13 [1,3,0,12,0,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71534
  decide +kernel

theorem step53138 : Forces 17 181 13 [1,3,0,0,12,10,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

end Pure17L181
