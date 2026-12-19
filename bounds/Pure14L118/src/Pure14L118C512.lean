import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32904 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step62574 : Forces 14 118 12 [1,3,10,0,0,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step108546 : Forces 14 118 13 [1,3,10,11,0,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step108547 : Forces 14 118 13 [1,3,10,11,12,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108548 : Forces 14 118 13 [1,3,10,11,0,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step177018 : Forces 14 118 16 [1,3,10,11,0,8,9,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step182837 : Forces 14 118 17 [1,3,10,11,15,8,9,0,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step182838 : Forces 14 118 17 [1,3,10,11,15,8,9,16,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step182839 : Forces 14 118 17 [1,3,10,11,15,8,9,0,6,12,16,5,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step177019 : Forces 14 118 16 [1,3,10,11,15,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182838⟩, True.intro⟩, True.intro⟩, step182839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177020 : Forces 14 118 16 [1,3,10,11,0,8,9,15,6,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step177021 : Forces 14 118 16 [1,3,10,11,0,8,9,0,6,12,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step167037 : Forces 14 118 15 [1,3,10,11,0,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step177018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177019⟩, True.intro⟩, True.intro⟩, step177020⟩, True.intro⟩, True.intro⟩, step177021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147770 : Forces 14 118 14 [1,3,10,11,0,8,9,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167037
  decide +kernel

theorem step108549 : Forces 14 118 13 [1,3,10,11,0,8,9,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147770
  decide +kernel

theorem step108550 : Forces 14 118 13 [1,3,10,11,0,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62575 : Forces 14 118 12 [1,3,10,11,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108547⟩, True.intro⟩, True.intro⟩, step108548⟩, True.intro⟩, step108549⟩, step108550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108551 : Forces 14 118 13 [1,3,10,0,11,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108552 : Forces 14 118 13 [1,3,10,12,11,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cd524b948389418420a),(422,p 0x1b6cc524a948389418420a),(94,p 0xdb65a924c941c420c),(235,p 0xdb252924c941c420c),(141,p 0xdae52924c841c420c),(47,p 0x1b294a26420e),(93,p 0x6ca5284210),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step108553 : Forces 14 118 13 [1,3,10,0,11,8,9,12,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step108554 : Forces 14 118 13 [1,3,10,0,11,8,9,0,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step108555 : Forces 14 118 13 [1,3,10,0,11,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62576 : Forces 14 118 12 [1,3,10,0,11,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108553⟩, True.intro⟩, step108554⟩, step108555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62577 : Forces 14 118 12 [1,3,10,0,0,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62578 : Forces 14 118 12 [1,3,10,0,0,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step62579 : Forces 14 118 12 [1,3,10,0,0,8,9,0,6,0,11,5,2] [] Required := by
  refine priced 10 [(1,p 0xa94a49321071a58841842082102),(1,p 0xa94a49321071a2108),(1,p 0x2a529221081a2108),(1,p 0x2a52922108162108),(2,p 0x52942108162108)] ?_
  decide +kernel

theorem step32905 : Forces 14 118 11 [1,3,10,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62575⟩, step62576⟩, True.intro⟩, True.intro⟩, step62577⟩, True.intro⟩, step62578⟩, step62579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62580 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108556 : Forces 14 118 13 [1,3,11,10,0,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step108557 : Forces 14 118 13 [1,3,11,10,12,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108558 : Forces 14 118 13 [1,3,11,10,0,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step147771 : Forces 14 118 14 [1,3,11,10,0,8,9,0,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147772 : Forces 14 118 14 [1,3,11,10,13,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step182840 : Forces 14 118 17 [1,3,11,10,0,8,9,13,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182841 : Forces 14 118 17 [1,3,11,10,16,8,9,13,6,12,0,5,2] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step182842 : Forces 14 118 17 [1,3,11,10,0,8,9,13,6,12,16,5,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step177022 : Forces 14 118 16 [1,3,11,10,0,8,9,13,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167038 : Forces 14 118 15 [1,3,11,10,0,8,9,13,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177022
  decide +kernel

theorem step147773 : Forces 14 118 14 [1,3,11,10,0,8,9,13,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167038
  decide +kernel

theorem step147774 : Forces 14 118 14 [1,3,11,10,0,8,9,0,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108559 : Forces 14 118 13 [1,3,11,10,0,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147772⟩, True.intro⟩, True.intro⟩, step147773⟩, True.intro⟩, True.intro⟩, step147774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108560 : Forces 14 118 13 [1,3,11,10,0,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62581 : Forces 14 118 12 [1,3,11,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108557⟩, True.intro⟩, True.intro⟩, step108558⟩, True.intro⟩, step108559⟩, step108560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108561 : Forces 14 118 13 [1,3,0,10,11,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108562 : Forces 14 118 13 [1,3,12,10,11,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108563 : Forces 14 118 13 [1,3,0,10,11,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step147775 : Forces 14 118 14 [1,3,0,10,11,8,9,0,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147776 : Forces 14 118 14 [1,3,13,10,11,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step147777 : Forces 14 118 14 [1,3,0,10,11,8,9,13,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147778 : Forces 14 118 14 [1,3,0,10,11,8,9,0,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108564 : Forces 14 118 13 [1,3,0,10,11,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147777⟩, True.intro⟩, True.intro⟩, step147778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108565 : Forces 14 118 13 [1,3,0,10,11,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62582 : Forces 14 118 12 [1,3,0,10,11,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108563⟩, True.intro⟩, step108564⟩, step108565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62583 : Forces 14 118 12 [1,3,0,10,0,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62584 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step108566 : Forces 14 118 13 [1,3,0,10,0,8,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108567 : Forces 14 118 13 [1,3,12,10,0,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147779 : Forces 14 118 14 [1,3,0,10,12,8,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147780 : Forces 14 118 14 [1,3,13,10,12,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147781 : Forces 14 118 14 [1,3,0,10,12,8,9,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step147782 : Forces 14 118 14 [1,3,0,10,12,8,9,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step108568 : Forces 14 118 13 [1,3,0,10,12,8,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147781⟩, True.intro⟩, step147782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108569 : Forces 14 118 13 [1,3,0,10,0,8,9,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108570 : Forces 14 118 13 [1,3,0,10,0,8,9,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62585 : Forces 14 118 12 [1,3,0,10,0,8,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108567⟩, True.intro⟩, step108568⟩, True.intro⟩, True.intro⟩, step108569⟩, True.intro⟩, step108570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32906 : Forces 14 118 11 [1,3,0,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62581⟩, True.intro⟩, step62582⟩, True.intro⟩, True.intro⟩, step62583⟩, True.intro⟩, step62584⟩, step62585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62586 : Forces 14 118 12 [1,3,0,0,10,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108571 : Forces 14 118 13 [1,3,11,0,10,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108572 : Forces 14 118 13 [1,3,11,12,10,8,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108573 : Forces 14 118 13 [1,3,11,0,10,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108574 : Forces 14 118 13 [1,3,11,0,10,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108575 : Forces 14 118 13 [1,3,11,0,10,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62587 : Forces 14 118 12 [1,3,11,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108573⟩, True.intro⟩, step108574⟩, step108575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108576 : Forces 14 118 13 [1,3,0,11,10,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108577 : Forces 14 118 13 [1,3,12,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step108578 : Forces 14 118 13 [1,3,0,11,10,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108579 : Forces 14 118 13 [1,3,0,11,10,8,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108580 : Forces 14 118 13 [1,3,0,11,10,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62588 : Forces 14 118 12 [1,3,0,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108578⟩, True.intro⟩, step108579⟩, step108580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62589 : Forces 14 118 12 [1,3,0,0,10,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62590 : Forces 14 118 12 [1,3,0,0,10,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step62591 : Forces 14 118 12 [1,3,0,0,10,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32907 : Forces 14 118 11 [1,3,0,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62587⟩, step62588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62589⟩, True.intro⟩, step62590⟩, step62591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62592 : Forces 14 118 12 [1,3,0,0,0,8,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62593 : Forces 14 118 12 [1,3,11,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step108581 : Forces 14 118 13 [1,3,0,11,0,8,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108582 : Forces 14 118 13 [1,3,12,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147783 : Forces 14 118 14 [1,3,0,11,12,8,9,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147784 : Forces 14 118 14 [1,3,13,11,12,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147785 : Forces 14 118 14 [1,3,0,11,12,8,9,10,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step147786 : Forces 14 118 14 [1,3,0,11,12,8,9,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108583 : Forces 14 118 13 [1,3,0,11,12,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147785⟩, step147786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147787 : Forces 14 118 14 [1,3,0,11,0,8,9,10,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147788 : Forces 14 118 14 [1,3,13,11,0,8,9,10,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step147789 : Forces 14 118 14 [1,3,0,11,13,8,9,10,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step147790 : Forces 14 118 14 [1,3,0,11,0,8,9,10,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108584 : Forces 14 118 13 [1,3,0,11,0,8,9,10,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147788⟩, True.intro⟩, step147789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108585 : Forces 14 118 13 [1,3,0,11,0,8,9,10,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62594 : Forces 14 118 12 [1,3,0,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108582⟩, True.intro⟩, step108583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108584⟩, step108585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62595 : Forces 14 118 12 [1,3,0,0,11,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step62596 : Forces 14 118 12 [1,3,0,0,0,8,9,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step62597 : Forces 14 118 12 [1,3,0,0,0,8,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32908 : Forces 14 118 11 [1,3,0,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62593⟩, step62594⟩, step62595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62596⟩, step62597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62598 : Forces 14 118 12 [1,3,0,0,0,8,9,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step108586 : Forces 14 118 13 [1,3,11,0,0,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step147791 : Forces 14 118 14 [1,3,11,12,0,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step147792 : Forces 14 118 14 [1,3,11,12,13,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147793 : Forces 14 118 14 [1,3,11,12,0,8,9,13,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step147794 : Forces 14 118 14 [1,3,11,12,0,8,9,0,6,10,13,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step108587 : Forces 14 118 13 [1,3,11,12,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147792⟩, True.intro⟩, True.intro⟩, step147793⟩, True.intro⟩, True.intro⟩, step147794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147795 : Forces 14 118 14 [1,3,11,0,12,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147796 : Forces 14 118 14 [1,3,11,13,12,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147797 : Forces 14 118 14 [1,3,11,0,12,8,9,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147798 : Forces 14 118 14 [1,3,11,0,12,8,9,0,6,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108588 : Forces 14 118 13 [1,3,11,0,12,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147797⟩, True.intro⟩, True.intro⟩, step147798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108589 : Forces 14 118 13 [1,3,11,0,0,8,9,12,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step108590 : Forces 14 118 13 [1,3,11,0,0,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62599 : Forces 14 118 12 [1,3,11,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108587⟩, step108588⟩, True.intro⟩, True.intro⟩, step108589⟩, True.intro⟩, True.intro⟩, step108590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108591 : Forces 14 118 13 [1,3,0,11,0,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108592 : Forces 14 118 13 [1,3,12,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step147799 : Forces 14 118 14 [1,3,0,11,12,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147800 : Forces 14 118 14 [1,3,13,11,12,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147801 : Forces 14 118 14 [1,3,0,11,12,8,9,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147802 : Forces 14 118 14 [1,3,0,11,12,8,9,0,6,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108593 : Forces 14 118 13 [1,3,0,11,12,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147801⟩, True.intro⟩, True.intro⟩, step147802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147803 : Forces 14 118 14 [1,3,0,11,0,8,9,12,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147804 : Forces 14 118 14 [1,3,13,11,0,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147805 : Forces 14 118 14 [1,3,0,11,13,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147806 : Forces 14 118 14 [1,3,0,11,0,8,9,12,6,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108594 : Forces 14 118 13 [1,3,0,11,0,8,9,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147804⟩, True.intro⟩, step147805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108595 : Forces 14 118 13 [1,3,0,11,0,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step62600 : Forces 14 118 12 [1,3,0,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108592⟩, True.intro⟩, step108593⟩, True.intro⟩, True.intro⟩, step108594⟩, True.intro⟩, True.intro⟩, step108595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108596 : Forces 14 118 13 [1,3,0,0,11,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108597 : Forces 14 118 13 [1,3,12,0,11,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step147807 : Forces 14 118 14 [1,3,0,12,11,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147808 : Forces 14 118 14 [1,3,13,12,11,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147809 : Forces 14 118 14 [1,3,0,12,11,8,9,13,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147810 : Forces 14 118 14 [1,3,0,12,11,8,9,0,6,10,13,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step108598 : Forces 14 118 13 [1,3,0,12,11,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147809⟩, True.intro⟩, True.intro⟩, step147810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108599 : Forces 14 118 13 [1,3,0,0,11,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108600 : Forces 14 118 13 [1,3,0,0,11,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62601 : Forces 14 118 12 [1,3,0,0,11,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108597⟩, step108598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108599⟩, True.intro⟩, True.intro⟩, step108600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62602 : Forces 14 118 12 [1,3,0,0,0,8,9,11,6,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step62603 : Forces 14 118 12 [1,3,0,0,0,8,9,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32909 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62599⟩, step62600⟩, step62601⟩, True.intro⟩, True.intro⟩, step62602⟩, True.intro⟩, True.intro⟩, step62603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32910 : Forces 14 118 11 [1,3,0,0,0,8,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17556 : Forces 14 118 10 [1,3,0,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32905⟩, step32906⟩, step32907⟩, True.intro⟩, True.intro⟩, step32908⟩, True.intro⟩, step32909⟩, step32910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32911 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32912 : Forces 14 118 11 [1,3,10,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step62604 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step62605 : Forces 14 118 12 [1,3,11,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108601 : Forces 14 118 13 [1,3,0,10,11,8,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108602 : Forces 14 118 13 [1,3,12,10,11,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108603 : Forces 14 118 13 [1,3,0,10,11,8,12,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step108604 : Forces 14 118 13 [1,3,0,10,11,8,0,9,6,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step108605 : Forces 14 118 13 [1,3,0,10,11,8,0,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62606 : Forces 14 118 12 [1,3,0,10,11,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108603⟩, True.intro⟩, True.intro⟩, step108604⟩, step108605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108606 : Forces 14 118 13 [1,3,0,10,0,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108607 : Forces 14 118 13 [1,3,12,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108608 : Forces 14 118 13 [1,3,0,10,12,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step147811 : Forces 14 118 14 [1,3,0,10,0,8,11,9,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147812 : Forces 14 118 14 [1,3,13,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step147813 : Forces 14 118 14 [1,3,0,10,13,8,11,9,6,12,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step147814 : Forces 14 118 14 [1,3,0,10,0,8,11,9,6,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108609 : Forces 14 118 13 [1,3,0,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147812⟩, True.intro⟩, step147813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108610 : Forces 14 118 13 [1,3,0,10,0,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62607 : Forces 14 118 12 [1,3,0,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108607⟩, True.intro⟩, step108608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108609⟩, step108610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108611 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108612 : Forces 14 118 13 [1,3,12,10,0,8,0,9,6,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step108613 : Forces 14 118 13 [1,3,0,10,12,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147815 : Forces 14 118 14 [1,3,0,10,0,8,12,9,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147816 : Forces 14 118 14 [1,3,13,10,0,8,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147817 : Forces 14 118 14 [1,3,0,10,13,8,12,9,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147818 : Forces 14 118 14 [1,3,0,10,0,8,12,9,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108614 : Forces 14 118 13 [1,3,0,10,0,8,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147816⟩, True.intro⟩, step147817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108615 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,11,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62608 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108612⟩, True.intro⟩, step108613⟩, True.intro⟩, step108614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108616 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step108617 : Forces 14 118 13 [1,3,12,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147819 : Forces 14 118 14 [1,3,0,10,12,8,0,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147820 : Forces 14 118 14 [1,3,13,10,12,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147821 : Forces 14 118 14 [1,3,0,10,12,8,13,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step147822 : Forces 14 118 14 [1,3,0,10,12,8,0,9,6,13,11,5,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step108618 : Forces 14 118 13 [1,3,0,10,12,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147821⟩, True.intro⟩, True.intro⟩, step147822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147823 : Forces 14 118 14 [1,3,0,10,0,8,12,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147824 : Forces 14 118 14 [1,3,13,10,0,8,12,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147825 : Forces 14 118 14 [1,3,0,10,13,8,12,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147826 : Forces 14 118 14 [1,3,0,10,0,8,12,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step108619 : Forces 14 118 13 [1,3,0,10,0,8,12,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147824⟩, True.intro⟩, step147825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108620 : Forces 14 118 13 [1,3,0,10,0,8,0,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62609 : Forces 14 118 12 [1,3,0,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108617⟩, True.intro⟩, step108618⟩, True.intro⟩, step108619⟩, True.intro⟩, True.intro⟩, step108620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32913 : Forces 14 118 11 [1,3,0,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62605⟩, True.intro⟩, step62606⟩, True.intro⟩, step62607⟩, True.intro⟩, True.intro⟩, step62608⟩, step62609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62610 : Forces 14 118 12 [1,3,0,0,10,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step62611 : Forces 14 118 12 [1,3,11,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108621 : Forces 14 118 13 [1,3,0,11,10,8,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108622 : Forces 14 118 13 [1,3,12,11,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step108623 : Forces 14 118 13 [1,3,0,11,10,8,12,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step108624 : Forces 14 118 13 [1,3,0,11,10,8,0,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step147827 : Forces 14 118 14 [1,3,0,11,10,8,0,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147828 : Forces 14 118 14 [1,3,13,11,10,8,0,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step147829 : Forces 14 118 14 [1,3,0,11,10,8,13,9,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147830 : Forces 14 118 14 [1,3,0,11,10,8,0,9,6,13,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step108625 : Forces 14 118 13 [1,3,0,11,10,8,0,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step147827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147829⟩, True.intro⟩, True.intro⟩, step147830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62612 : Forces 14 118 12 [1,3,0,11,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108623⟩, True.intro⟩, True.intro⟩, step108624⟩, step108625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108626 : Forces 14 118 13 [1,3,0,0,10,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108627 : Forces 14 118 13 [1,3,12,0,10,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147831 : Forces 14 118 14 [1,3,0,12,10,8,11,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147832 : Forces 14 118 14 [1,3,13,12,10,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step147833 : Forces 14 118 14 [1,3,0,12,10,8,11,9,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step147834 : Forces 14 118 14 [1,3,0,12,10,8,11,9,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108628 : Forces 14 118 13 [1,3,0,12,10,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147833⟩, step147834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108629 : Forces 14 118 13 [1,3,0,0,10,8,11,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108630 : Forces 14 118 13 [1,3,0,0,10,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62613 : Forces 14 118 12 [1,3,0,0,10,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108627⟩, step108628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108629⟩, step108630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62614 : Forces 14 118 12 [1,3,0,0,10,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step62615 : Forces 14 118 12 [1,3,0,0,10,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32914 : Forces 14 118 11 [1,3,0,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62611⟩, step62612⟩, True.intro⟩, True.intro⟩, step62613⟩, True.intro⟩, True.intro⟩, step62614⟩, step62615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62616 : Forces 14 118 12 [1,3,0,0,0,8,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step62617 : Forces 14 118 12 [1,3,11,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108631 : Forces 14 118 13 [1,3,0,11,0,8,10,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step108632 : Forces 14 118 13 [1,3,12,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147835 : Forces 14 118 14 [1,3,0,11,12,8,10,9,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147836 : Forces 14 118 14 [1,3,13,11,12,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step147837 : Forces 14 118 14 [1,3,0,11,12,8,10,9,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step147838 : Forces 14 118 14 [1,3,0,11,12,8,10,9,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108633 : Forces 14 118 13 [1,3,0,11,12,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147837⟩, step147838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108634 : Forces 14 118 13 [1,3,0,11,0,8,10,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step108635 : Forces 14 118 13 [1,3,0,11,0,8,10,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62618 : Forces 14 118 12 [1,3,0,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108632⟩, True.intro⟩, step108633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108634⟩, step108635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62619 : Forces 14 118 12 [1,3,0,0,11,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step108636 : Forces 14 118 13 [1,3,0,0,0,8,10,9,6,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step108637 : Forces 14 118 13 [1,3,12,0,0,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step147839 : Forces 14 118 14 [1,3,0,12,0,8,10,9,6,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147840 : Forces 14 118 14 [1,3,13,12,0,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step147841 : Forces 14 118 14 [1,3,0,12,13,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step147842 : Forces 14 118 14 [1,3,0,12,0,8,10,9,6,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108638 : Forces 14 118 13 [1,3,0,12,0,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step147839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147840⟩, True.intro⟩, step147841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108639 : Forces 14 118 13 [1,3,0,0,12,8,10,9,6,11,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step108640 : Forces 14 118 13 [1,3,0,0,0,8,10,9,6,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step62620 : Forces 14 118 12 [1,3,0,0,0,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step108636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108637⟩, step108638⟩, step108639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62621 : Forces 14 118 12 [1,3,0,0,0,8,10,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32915 : Forces 14 118 11 [1,3,0,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62617⟩, step62618⟩, step62619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62620⟩, step62621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62622 : Forces 14 118 12 [1,3,0,0,0,8,0,9,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62623 : Forces 14 118 12 [1,3,11,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108641 : Forces 14 118 13 [1,3,0,11,0,8,0,9,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108642 : Forces 14 118 13 [1,3,12,11,0,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108643 : Forces 14 118 13 [1,3,0,11,12,8,0,9,6,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147843 : Forces 14 118 14 [1,3,0,11,0,8,12,9,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147844 : Forces 14 118 14 [1,3,13,11,0,8,12,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147845 : Forces 14 118 14 [1,3,0,11,13,8,12,9,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147846 : Forces 14 118 14 [1,3,0,11,0,8,12,9,6,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108644 : Forces 14 118 13 [1,3,0,11,0,8,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147844⟩, True.intro⟩, step147845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108645 : Forces 14 118 13 [1,3,0,11,0,8,0,9,6,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62624 : Forces 14 118 12 [1,3,0,11,0,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108642⟩, True.intro⟩, step108643⟩, True.intro⟩, step108644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62625 : Forces 14 118 12 [1,3,0,0,11,8,0,9,6,10,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step108646 : Forces 14 118 13 [1,3,0,0,0,8,11,9,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step108647 : Forces 14 118 13 [1,3,12,0,0,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step147847 : Forces 14 118 14 [1,3,0,12,0,8,11,9,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147848 : Forces 14 118 14 [1,3,13,12,0,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step147849 : Forces 14 118 14 [1,3,0,12,13,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step147850 : Forces 14 118 14 [1,3,0,12,0,8,11,9,6,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108648 : Forces 14 118 13 [1,3,0,12,0,8,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147848⟩, True.intro⟩, step147849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108649 : Forces 14 118 13 [1,3,0,0,12,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step108650 : Forces 14 118 13 [1,3,0,0,0,8,11,9,6,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62626 : Forces 14 118 12 [1,3,0,0,0,8,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108647⟩, step108648⟩, step108649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62627 : Forces 14 118 12 [1,3,0,0,0,8,0,9,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32916 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62623⟩, step62624⟩, step62625⟩, True.intro⟩, step62626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32917 : Forces 14 118 11 [1,3,0,0,0,8,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17557 : Forces 14 118 10 [1,3,0,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32912⟩, step32913⟩, step32914⟩, True.intro⟩, step32915⟩, True.intro⟩, True.intro⟩, step32916⟩, step32917⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
