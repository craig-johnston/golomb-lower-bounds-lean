import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90690 : Forces 17 181 15 [1,3,0,0,0,10,0,12,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90691 : Forces 17 181 15 [1,3,14,0,0,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step114344 : Forces 17 181 16 [1,3,0,14,0,10,0,12,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114345 : Forces 17 181 16 [1,3,15,14,0,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step114346 : Forces 17 181 16 [1,3,0,14,15,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step145037 : Forces 17 181 17 [1,3,0,14,0,10,15,12,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145038 : Forces 17 181 17 [1,3,16,14,0,10,15,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step145039 : Forces 17 181 17 [1,3,0,14,16,10,15,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step145040 : Forces 17 181 17 [1,3,0,14,0,10,15,12,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step167629 : Forces 17 181 18 [1,3,0,14,0,10,15,12,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167630 : Forces 17 181 18 [1,3,17,14,0,10,15,12,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step167631 : Forces 17 181 18 [1,3,0,14,17,10,15,12,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step167632 : Forces 17 181 18 [1,3,0,14,0,10,15,12,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step167633 : Forces 17 181 18 [1,3,0,14,0,10,15,12,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step145041 : Forces 17 181 17 [1,3,0,14,0,10,15,12,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167630⟩, True.intro⟩, step167631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167632⟩, True.intro⟩, True.intro⟩, step167633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145042 : Forces 17 181 17 [1,3,0,14,0,10,15,12,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114347 : Forces 17 181 16 [1,3,0,14,0,10,15,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145038⟩, True.intro⟩, step145039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145040⟩, True.intro⟩, step145041⟩, step145042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114348 : Forces 17 181 16 [1,3,0,14,0,10,0,12,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(606,p 0x2185062c6b14318918c41728e626394834618830c2),(152,p 0x85b318b18c51320e61e294824418820c2),(151,p 0x85b318b18c51320e61a294824418820c2),(152,p 0x42c98c5911ce61a294824418820c2)] ?_
  decide +kernel

theorem step145043 : Forces 17 181 17 [1,3,0,14,0,10,0,12,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step145044 : Forces 17 181 17 [1,3,16,14,0,10,0,12,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step145045 : Forces 17 181 17 [1,3,0,14,16,10,0,12,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step167634 : Forces 17 181 18 [1,3,0,14,0,10,16,12,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167635 : Forces 17 181 18 [1,3,17,14,0,10,16,12,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step167636 : Forces 17 181 18 [1,3,0,14,17,10,16,12,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167637 : Forces 17 181 18 [1,3,0,14,0,10,16,12,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step167638 : Forces 17 181 18 [1,3,0,14,0,10,16,12,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step145046 : Forces 17 181 17 [1,3,0,14,0,10,16,12,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167635⟩, True.intro⟩, step167636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167637⟩, True.intro⟩, True.intro⟩, step167638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145047 : Forces 17 181 17 [1,3,0,14,0,10,0,12,9,16,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab1ad51728e622394834618830c2),(370,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step145048 : Forces 17 181 17 [1,3,0,14,0,10,0,12,9,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114349 : Forces 17 181 16 [1,3,0,14,0,10,0,12,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145044⟩, True.intro⟩, step145045⟩, True.intro⟩, step145046⟩, True.intro⟩, True.intro⟩, step145047⟩, True.intro⟩, True.intro⟩, step145048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114350 : Forces 17 181 16 [1,3,0,14,0,10,0,12,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 7 9 12 14 21 ?_
  decide +kernel

theorem step90692 : Forces 17 181 15 [1,3,0,14,0,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114345⟩, True.intro⟩, step114346⟩, True.intro⟩, step114347⟩, True.intro⟩, True.intro⟩, step114348⟩, True.intro⟩, step114349⟩, step114350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90693 : Forces 17 181 15 [1,3,0,0,14,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x430a0c59b314918a41728e612728f34618830c2),(215,p 0x42d98c5972d4914a41320e60e728d24418820c2),(215,p 0x3a63182d4a0e73891c318818c2),(108,p 0x366318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step114351 : Forces 17 181 16 [1,3,0,0,0,10,14,12,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step114352 : Forces 17 181 16 [1,3,15,0,0,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step145049 : Forces 17 181 17 [1,3,0,15,0,10,14,12,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145050 : Forces 17 181 17 [1,3,16,15,0,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step145051 : Forces 17 181 17 [1,3,0,15,16,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145052 : Forces 17 181 17 [1,3,0,15,0,10,14,12,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step145053 : Forces 17 181 17 [1,3,0,15,0,10,14,12,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145054 : Forces 17 181 17 [1,3,0,15,0,10,14,12,9,0,8,0,16,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x85062cd98a48c5205a8e294626394834618830c2),(416,p 0x1f358b2e5a9229481e314824418820c2),(834,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step114353 : Forces 17 181 16 [1,3,0,15,0,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145050⟩, True.intro⟩, step145051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145052⟩, True.intro⟩, step145053⟩, step145054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114354 : Forces 17 181 16 [1,3,0,0,15,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 250 [(2,p 0x10c283166cc52462902d4716a31134618830c2),(9,p 0x10c2831664c5245a902d4714a31134618830c2),(7,p 0x10c2831664c5245a902d4714a30f34518828c2),(1,p 0x2164c62cb96a48b24418820c2),(14,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step114355 : Forces 17 181 16 [1,3,0,0,0,10,14,12,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114356 : Forces 17 181 16 [1,3,0,0,0,10,14,12,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 99 [(6,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(1,p 0x10a0d6106acc98a48b520528e44d2c518828c2),(3,p 0x39ad2e52922c91c318818c2),(3,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step114357 : Forces 17 181 16 [1,3,0,0,0,10,14,12,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90694 : Forces 17 181 15 [1,3,0,0,0,10,14,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114352⟩, step114353⟩, step114354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114355⟩, True.intro⟩, step114356⟩, step114357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90695 : Forces 17 181 15 [1,3,0,0,0,10,0,12,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(148,p 0x430a0c58e628631231882e51cc4cf34618830c2),(445,p 0x430a0c58d628631231882e51cc4cf34618830c2),(296,p 0x10b66316318a2641cc3cb24418820c2),(148,p 0x859318b2239cc34b24418820c2),(74,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step90696 : Forces 17 181 15 [1,3,0,0,0,10,0,12,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(645,p 0x42835841ab36629231482e51cc4cf34618830c2),(144,p 0x42735835ab325a9229482641cc34b24418820c2),(71,p 0x1cd69729492239cc3491c318818c2),(72,p 0x735a2d4a2239cc2c91c318818c2),(72,p 0x6b5a2d4a2239cc2c91c318818c2),(250,p 0x1ad68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90697 : Forces 17 181 15 [1,3,0,0,0,10,0,12,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71715 : Forces 17 181 14 [1,3,0,0,0,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90691⟩, step90692⟩, step90693⟩, True.intro⟩, step90694⟩, True.intro⟩, True.intro⟩, step90695⟩, True.intro⟩, step90696⟩, step90697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53716 : Forces 17 181 13 [1,3,0,0,0,10,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71715
  decide +kernel

theorem step90698 : Forces 17 181 15 [1,3,0,0,0,10,0,0,9,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624cae51cc4cf34618830c2),(4,p 0x861418b1ac50c624bae51cc44f34618830c2),(12,p 0x861398b1ac50c624baa49cc44f34518828c2),(8,p 0x42d98c58c628aa641cc3cb24418820c2),(4,p 0x1b64c62c8a239cc3491c318818c2),(2,p 0x1b318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step90699 : Forces 17 181 15 [1,3,14,0,0,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step114358 : Forces 17 181 16 [1,3,0,14,0,10,0,0,9,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step114359 : Forces 17 181 16 [1,3,15,14,0,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step114360 : Forces 17 181 16 [1,3,0,14,15,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step145055 : Forces 17 181 17 [1,3,0,14,0,10,15,0,9,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145056 : Forces 17 181 17 [1,3,16,14,0,10,15,0,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step145057 : Forces 17 181 17 [1,3,0,14,16,10,15,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x861418b1cc50d624c96838a4184a0a34618830c2),(416,p 0x216cc62c631454941c420c24418820c2),(834,p 0x1d64c62c4a101c318818c2)] ?_
  decide +kernel

theorem step145058 : Forces 17 181 17 [1,3,0,14,0,10,15,16,9,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step145059 : Forces 17 181 17 [1,3,0,14,0,10,15,0,9,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835435a9325a0e2d0626414834618830c2),(513,p 0x1ad689420314a1c318818c2),(769,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step145060 : Forces 17 181 17 [1,3,0,14,0,10,15,0,9,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step114361 : Forces 17 181 16 [1,3,0,14,0,10,15,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145056⟩, True.intro⟩, step145057⟩, True.intro⟩, True.intro⟩, step145058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145059⟩, step145060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114362 : Forces 17 181 16 [1,3,0,14,0,10,0,15,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(508,p 0x2185062c7314318918c41728e626394834618830c2),(396,p 0x85b318b18c51320e61e314824418820c2),(56,p 0x85b318b18c51320e61e294824418820c2),(113,p 0x42c98c5911ce61a294824418820c2),(170,p 0xdb263163c7398314a1c318818c2)] ?_
  decide +kernel

theorem step114363 : Forces 17 181 16 [1,3,0,14,0,10,0,0,9,12,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735465728e622394834618830c2),(666,p 0x1ad6913c7398314a1c318818c2),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step114364 : Forces 17 181 16 [1,3,0,14,0,10,0,0,9,12,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step90700 : Forces 17 181 15 [1,3,0,14,0,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114359⟩, True.intro⟩, step114360⟩, True.intro⟩, step114361⟩, step114362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114363⟩, step114364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90701 : Forces 17 181 15 [1,3,0,0,14,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(492,p 0x430a0c58e628631265728e612728f34618830c2),(164,p 0x216cc62c631455320e60e728d24418820c2),(164,p 0x859318b2688e730b24318818c2),(819,p 0x759318b2678e730b1c318818c2),(492,p 0x739c2108)] ?_
  decide +kernel

theorem step90702 : Forces 17 181 15 [1,3,0,0,0,10,14,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e628631264b41c520c4cf34618830c2),(476,p 0x7d9318b26420e34b1c318818c2),(953,p 0x1d64c62c4a103491c318818c2)] ?_
  decide +kernel

theorem step90703 : Forces 17 181 15 [1,3,0,0,0,10,0,14,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(148,p 0x430a0c58e628631231882e51cc4cf34618830c2),(445,p 0x430a0c58d628631231882e51cc4cf34618830c2),(296,p 0x10b66316318a2641cc3cb24418820c2),(148,p 0x859318b2239cc34b24418820c2),(74,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step90704 : Forces 17 181 15 [1,3,0,0,0,10,0,0,9,12,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x42835841ab20d5106a4cb259cc4cf34618830c2),(513,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(769,p 0x35ad2239ce2c91c318818c2),(641,p 0x739c2108)] ?_
  decide +kernel

theorem step90705 : Forces 17 181 15 [1,3,0,0,0,10,0,0,9,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71716 : Forces 17 181 14 [1,3,0,0,0,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90699⟩, step90700⟩, step90701⟩, True.intro⟩, step90702⟩, step90703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90704⟩, step90705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53717 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71716
  decide +kernel

theorem step53718 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(301,p 0x8506b0835674c524cae51cc4cf34618830c2),(301,p 0x8506b083566cc524cae51cc44f34618830c2),(100,p 0x8506b083566cc524baa49cc44f34518828c2),(50,p 0x8506b0735664c524ba649cc3cd2c418820c2),(75,p 0x1ad68a52889e39cc2c91c318818c2),(326,p 0xa52889e39cc2c91c318818c2),(75,p 0x294a2239ce2c91c318818c2),(251,p 0x739c2108)] ?_
  decide +kernel

theorem step53719 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,0,8,0,12,6,5,2] [] Required := by
  refine priced 10004 [(69,p 0x42831684e524cae59cc4d134618830c2),(343,p 0x4283166cc524baa49cc44f34618830c2),(207,p 0x42831664b524ba649cc3cd24418820c2),(343,p 0x3663165ca5249a239cc34b1c318818c2),(584,p 0x63185ca5249a239cc34b1c318818c2),(344,p 0x63185ca5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step53720 : Forces 17 181 13 [1,3,0,0,0,0,10,0,9,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53721 : Forces 17 181 13 [1,3,12,0,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step90706 : Forces 17 181 15 [1,3,0,12,0,0,10,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step90707 : Forces 17 181 15 [1,3,14,12,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step114365 : Forces 17 181 16 [1,3,0,12,14,0,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step114366 : Forces 17 181 16 [1,3,15,12,14,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062d098a49931072e518a24c41061873083982),(46,p 0x2185062d098a49931072a498a20c40e61863083182),(2,p 0x2185062cf98a4992d072a498a20c40e61863083182),(78,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(321,p 0x861418b3262925ca41c99062873103186),(379,p 0x42f98c5992d492a4a0e4473143188),(81,p 0x216cc62cc96a495250722398a),(308,p 0x2164c62cb96a49521071e398a),(14,p 0x1b318c14a51121071e318a),(29,p 0x1b318c14a508420318c),(978,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step145061 : Forces 17 181 17 [1,3,0,12,14,15,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145062 : Forces 17 181 17 [1,3,16,12,14,15,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step145063 : Forces 17 181 17 [1,3,0,12,14,15,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step145064 : Forces 17 181 17 [1,3,0,12,14,15,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step167639 : Forces 17 181 18 [1,3,0,12,14,15,10,0,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167640 : Forces 17 181 18 [1,3,17,12,14,15,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step167641 : Forces 17 181 18 [1,3,0,12,14,15,10,17,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step167642 : Forces 17 181 18 [1,3,0,12,14,15,10,0,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167643 : Forces 17 181 18 [1,3,0,12,14,15,10,0,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 39 ?_
  decide +kernel

theorem step145065 : Forces 17 181 17 [1,3,0,12,14,15,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167641⟩, True.intro⟩, step167642⟩, True.intro⟩, True.intro⟩, step167643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145066 : Forces 17 181 17 [1,3,0,12,14,15,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114367 : Forces 17 181 16 [1,3,0,12,14,15,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145063⟩, True.intro⟩, step145064⟩, True.intro⟩, step145065⟩, step145066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114368 : Forces 17 181 16 [1,3,0,12,14,0,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(152,p 0x42c98c5972d491e318a24418820c2),(303,p 0x36c98c59729491e318a1c318818c2)] ?_
  decide +kernel

theorem step145067 : Forces 17 181 17 [1,3,0,12,14,0,10,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145068 : Forces 17 181 17 [1,3,16,12,14,0,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step145069 : Forces 17 181 17 [1,3,0,12,14,16,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step145070 : Forces 17 181 17 [1,3,0,12,14,0,10,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145071 : Forces 17 181 17 [1,3,0,12,14,0,10,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145072 : Forces 17 181 17 [1,3,0,12,14,0,10,0,9,15,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x85062c631431892e5a0e4c831439882c518828c2),(666,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step114369 : Forces 17 181 16 [1,3,0,12,14,0,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145068⟩, True.intro⟩, True.intro⟩, step145069⟩, True.intro⟩, step145070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145071⟩, step145072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114370 : Forces 17 181 16 [1,3,0,12,14,0,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831439882c518828c2),(1,p 0x294a10840631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step114371 : Forces 17 181 16 [1,3,0,12,14,0,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90708 : Forces 17 181 15 [1,3,0,12,14,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114366⟩, True.intro⟩, True.intro⟩, step114367⟩, True.intro⟩, step114368⟩, True.intro⟩, step114369⟩, True.intro⟩, step114370⟩, step114371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114372 : Forces 17 181 16 [1,3,0,12,0,14,10,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114373 : Forces 17 181 16 [1,3,15,12,0,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step145073 : Forces 17 181 17 [1,3,0,12,15,14,10,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145074 : Forces 17 181 17 [1,3,16,12,15,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step167644 : Forces 17 181 18 [1,3,0,12,15,14,10,16,9,0,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c34618830c2),(4,p 0x430a0c59b314916a40b51c528c34618830c2),(12,p 0x2184e62cd98a48b520528e34518828c2),(8,p 0x10b6631664b524529024418820c2),(4,p 0x6d9318b2e52921c318818c2),(2,p 0x6cc63052941c318818c2)] ?_
  decide +kernel

theorem step167645 : Forces 17 181 18 [1,3,17,12,15,14,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step167646 : Forces 17 181 18 [1,3,0,12,15,14,10,16,9,17,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167647 : Forces 17 181 18 [1,3,0,12,15,14,10,16,9,0,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167648 : Forces 17 181 18 [1,3,0,12,15,14,10,16,9,0,8,0,17,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a40b51c528c34618830c2),(333,p 0x36631664b524529024418820c2)] ?_
  decide +kernel

theorem step145075 : Forces 17 181 17 [1,3,0,12,15,14,10,16,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167646⟩, True.intro⟩, step167647⟩, step167648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145076 : Forces 17 181 17 [1,3,0,12,15,14,10,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step145077 : Forces 17 181 17 [1,3,0,12,15,14,10,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145078 : Forces 17 181 17 [1,3,0,12,15,14,10,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114374 : Forces 17 181 16 [1,3,0,12,15,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145075⟩, True.intro⟩, step145076⟩, True.intro⟩, step145077⟩, step145078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114375 : Forces 17 181 16 [1,3,0,12,0,14,10,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114376 : Forces 17 181 16 [1,3,0,12,0,14,10,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step145079 : Forces 17 181 17 [1,3,0,12,0,14,10,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step145080 : Forces 17 181 17 [1,3,16,12,0,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step167649 : Forces 17 181 18 [1,3,0,12,16,14,10,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step175854 : Forces 17 181 19 [1,3,17,12,16,14,10,0,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step175855 : Forces 17 181 19 [1,3,17,12,16,14,10,18,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step177520 : Forces 17 181 20 [1,3,17,12,16,14,10,0,9,18,8,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a),(4,p 0x2141ac20d58d6a8b96838a418420a),(12,p 0x2141ac1cd58d6a8b948389418420a),(8,p 0x426b5854941c420c),(4,p 0x35ad22420e),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step177521 : Forces 17 181 20 [1,3,17,12,16,14,10,19,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 2 7 7 12 69 ?_
  decide +kernel

theorem step177522 : Forces 17 181 20 [1,3,17,12,16,14,10,0,9,18,8,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step175856 : Forces 17 181 19 [1,3,17,12,16,14,10,0,9,18,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175857 : Forces 17 181 19 [1,3,17,12,16,14,10,0,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step167650 : Forces 17 181 18 [1,3,17,12,16,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175855⟩, True.intro⟩, step175856⟩, True.intro⟩, True.intro⟩, step175857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167651 : Forces 17 181 18 [1,3,0,12,16,14,10,17,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167652 : Forces 17 181 18 [1,3,0,12,16,14,10,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step167653 : Forces 17 181 18 [1,3,0,12,16,14,10,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step145081 : Forces 17 181 17 [1,3,0,12,16,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167651⟩, True.intro⟩, step167652⟩, True.intro⟩, True.intro⟩, step167653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167654 : Forces 17 181 18 [1,3,0,12,0,14,10,16,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175858 : Forces 17 181 19 [1,3,17,12,0,14,10,16,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175859 : Forces 17 181 19 [1,3,17,12,18,14,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 32 ?_
  decide +kernel

theorem step175860 : Forces 17 181 19 [1,3,17,12,0,14,10,16,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175861 : Forces 17 181 19 [1,3,17,12,0,14,10,16,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step167655 : Forces 17 181 18 [1,3,17,12,0,14,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175860⟩, True.intro⟩, True.intro⟩, step175861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167656 : Forces 17 181 18 [1,3,0,12,17,14,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167657 : Forces 17 181 18 [1,3,0,12,0,14,10,16,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step167658 : Forces 17 181 18 [1,3,0,12,0,14,10,16,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145082 : Forces 17 181 17 [1,3,0,12,0,14,10,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167655⟩, True.intro⟩, step167656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167657⟩, True.intro⟩, True.intro⟩, step167658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145083 : Forces 17 181 17 [1,3,0,12,0,14,10,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step145084 : Forces 17 181 17 [1,3,0,12,0,14,10,0,9,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114377 : Forces 17 181 16 [1,3,0,12,0,14,10,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145080⟩, True.intro⟩, step145081⟩, True.intro⟩, True.intro⟩, step145082⟩, True.intro⟩, step145083⟩, True.intro⟩, True.intro⟩, step145084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114378 : Forces 17 181 16 [1,3,0,12,0,14,10,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90709 : Forces 17 181 15 [1,3,0,12,0,14,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114373⟩, True.intro⟩, step114374⟩, True.intro⟩, True.intro⟩, step114375⟩, True.intro⟩, step114376⟩, True.intro⟩, step114377⟩, step114378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90710 : Forces 17 181 15 [1,3,0,12,0,0,10,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(351,p 0x4309cc599314916a40b51c9a239482c518828c2),(526,p 0x4309cc599314916a40a51c9a239482c518828c2),(176,p 0x216cc62cc96a48a52089e294824418820c2),(175,p 0xeb263165cb52479a294824418820c2)] ?_
  decide +kernel

theorem step114379 : Forces 17 181 16 [1,3,0,12,0,0,10,0,9,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step114380 : Forces 17 181 16 [1,3,15,12,0,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step145085 : Forces 17 181 17 [1,3,0,12,15,0,10,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step145086 : Forces 17 181 17 [1,3,16,12,15,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step145087 : Forces 17 181 17 [1,3,0,12,15,16,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step145088 : Forces 17 181 17 [1,3,0,12,15,0,10,16,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145089 : Forces 17 181 17 [1,3,0,12,15,0,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step145090 : Forces 17 181 17 [1,3,0,12,15,0,10,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114381 : Forces 17 181 16 [1,3,0,12,15,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145086⟩, True.intro⟩, True.intro⟩, step145087⟩, True.intro⟩, step145088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145089⟩, step145090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145091 : Forces 17 181 17 [1,3,0,12,0,15,10,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145092 : Forces 17 181 17 [1,3,16,12,0,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step145093 : Forces 17 181 17 [1,3,0,12,16,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step145094 : Forces 17 181 17 [1,3,0,12,0,15,10,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step167659 : Forces 17 181 18 [1,3,0,12,0,15,10,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167660 : Forces 17 181 18 [1,3,17,12,0,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x109ad61325071a3148),(1428,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step175862 : Forces 17 181 19 [1,3,0,12,17,15,10,0,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175863 : Forces 17 181 19 [1,3,18,12,17,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step177523 : Forces 17 181 20 [1,3,0,12,17,15,10,18,9,14,8,16,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177524 : Forces 17 181 20 [1,3,19,12,17,15,10,18,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 22 ?_
  decide +kernel

theorem step177525 : Forces 17 181 20 [1,3,0,12,17,15,10,18,9,14,8,16,19,6,5,2] [] Required := by
  refine collision 4 6 12 16 32 ?_
  decide +kernel

theorem step175864 : Forces 17 181 19 [1,3,0,12,17,15,10,18,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175865 : Forces 17 181 19 [1,3,0,12,17,15,10,0,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167661 : Forces 17 181 18 [1,3,0,12,17,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175866 : Forces 17 181 19 [1,3,0,12,0,15,10,17,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175867 : Forces 17 181 19 [1,3,18,12,0,15,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step177526 : Forces 17 181 20 [1,3,0,12,18,15,10,17,9,14,8,16,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177527 : Forces 17 181 20 [1,3,19,12,18,15,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 22 ?_
  decide +kernel

theorem step177528 : Forces 17 181 20 [1,3,0,12,18,15,10,17,9,14,8,16,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step175868 : Forces 17 181 19 [1,3,0,12,18,15,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175869 : Forces 17 181 19 [1,3,0,12,0,15,10,17,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167662 : Forces 17 181 18 [1,3,0,12,0,15,10,17,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175867⟩, True.intro⟩, step175868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167663 : Forces 17 181 18 [1,3,0,12,0,15,10,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145095 : Forces 17 181 17 [1,3,0,12,0,15,10,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167660⟩, True.intro⟩, step167661⟩, True.intro⟩, True.intro⟩, step167662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145096 : Forces 17 181 17 [1,3,0,12,0,15,10,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114382 : Forces 17 181 16 [1,3,0,12,0,15,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145092⟩, True.intro⟩, step145093⟩, True.intro⟩, True.intro⟩, step145094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145095⟩, step145096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114383 : Forces 17 181 16 [1,3,0,12,0,0,10,15,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114384 : Forces 17 181 16 [1,3,0,12,0,0,10,0,9,14,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114385 : Forces 17 181 16 [1,3,0,12,0,0,10,0,9,14,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step90711 : Forces 17 181 15 [1,3,0,12,0,0,10,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114380⟩, True.intro⟩, step114381⟩, step114382⟩, True.intro⟩, step114383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114384⟩, step114385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90712 : Forces 17 181 15 [1,3,0,12,0,0,10,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10000 [(1000,p 0x42835839ab3262925ca41c99e39482c518828c2),(333,p 0x529421081a294a1c318818c2),(667,p 0x529421081a294a)] ?_
  decide +kernel

theorem step90713 : Forces 17 181 15 [1,3,0,12,0,0,10,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(192,p 0x21418b3662925cb41c9a2394834518828c2),(193,p 0x21418b3262925cb41c9a239482c518828c2),(192,p 0x21418b3262925ca41c99e39482c518828c2),(192,p 0x1b318b2e5a924c841c79a294824418820c2),(1154,p 0x19318b2e52924c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71717 : Forces 17 181 14 [1,3,0,12,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90707⟩, True.intro⟩, step90708⟩, step90709⟩, True.intro⟩, step90710⟩, True.intro⟩, step90711⟩, True.intro⟩, step90712⟩, step90713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53722 : Forces 17 181 13 [1,3,0,12,0,0,10,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71717
  decide +kernel

end Pure17L181
