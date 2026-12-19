import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26284 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step26285 : Forces 14 118 11 [1,6,10,0,0,9,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48623 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48624 : Forces 14 118 12 [1,6,11,10,0,9,8,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48625 : Forces 14 118 12 [1,6,0,10,11,9,8,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86744 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86745 : Forces 14 118 13 [1,6,12,10,0,9,8,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step86746 : Forces 14 118 13 [1,6,0,10,12,9,8,11,4,0,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step86747 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step86748 : Forces 14 118 13 [1,6,0,10,0,9,8,11,4,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step48626 : Forces 14 118 12 [1,6,0,10,0,9,8,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86745⟩, True.intro⟩, step86746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86747⟩, step86748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48627 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86749 : Forces 14 118 13 [1,6,0,10,0,9,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step160630 : Forces 14 118 15 [1,6,12,10,0,9,8,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step160631 : Forces 14 118 15 [1,6,12,10,14,9,8,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c),(1539,p 0x15294926420e)] ?_
  decide +kernel

theorem step160632 : Forces 14 118 15 [1,6,12,10,0,9,8,14,4,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step160633 : Forces 14 118 15 [1,6,12,10,0,9,8,0,4,14,11,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step132822 : Forces 14 118 14 [1,6,12,10,0,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160631⟩, True.intro⟩, True.intro⟩, step160632⟩, True.intro⟩, step160633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86750 : Forces 14 118 13 [1,6,12,10,0,9,8,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132822
  decide +kernel

theorem step160634 : Forces 14 118 15 [1,6,0,10,12,9,8,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160635 : Forces 14 118 15 [1,6,14,10,12,9,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step160636 : Forces 14 118 15 [1,6,0,10,12,9,8,14,4,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step160637 : Forces 14 118 15 [1,6,0,10,12,9,8,0,4,14,11,2,3] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step132823 : Forces 14 118 14 [1,6,0,10,12,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160636⟩, True.intro⟩, step160637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86751 : Forces 14 118 13 [1,6,0,10,12,9,8,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132823
  decide +kernel

theorem step86752 : Forces 14 118 13 [1,6,0,10,0,9,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86753 : Forces 14 118 13 [1,6,0,10,0,9,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48628 : Forces 14 118 12 [1,6,0,10,0,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86750⟩, True.intro⟩, step86751⟩, True.intro⟩, True.intro⟩, step86752⟩, True.intro⟩, step86753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26286 : Forces 14 118 11 [1,6,0,10,0,9,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48624⟩, True.intro⟩, step48625⟩, True.intro⟩, True.intro⟩, step48626⟩, True.intro⟩, step48627⟩, step48628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48629 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48630 : Forces 14 118 12 [1,6,11,0,10,9,8,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48631 : Forces 14 118 12 [1,6,0,11,10,9,8,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48632 : Forces 14 118 12 [1,6,0,0,10,9,8,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48633 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,11,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step86754 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86755 : Forces 14 118 13 [1,6,12,0,10,9,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step160638 : Forces 14 118 15 [1,6,0,12,10,9,8,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160639 : Forces 14 118 15 [1,6,14,12,10,9,8,0,4,0,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a9283894184a0a)] ?_
  decide +kernel

theorem step160640 : Forces 14 118 15 [1,6,0,12,10,9,8,14,4,0,11,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step160641 : Forces 14 118 15 [1,6,0,12,10,9,8,0,4,14,11,2,3] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step132824 : Forces 14 118 14 [1,6,0,12,10,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160640⟩, True.intro⟩, step160641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86756 : Forces 14 118 13 [1,6,0,12,10,9,8,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132824
  decide +kernel

theorem step86757 : Forces 14 118 13 [1,6,0,0,10,9,8,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86758 : Forces 14 118 13 [1,6,0,0,10,9,8,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48634 : Forces 14 118 12 [1,6,0,0,10,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86755⟩, step86756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86757⟩, True.intro⟩, step86758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26287 : Forces 14 118 11 [1,6,0,0,10,9,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48630⟩, step48631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48632⟩, True.intro⟩, step48633⟩, step48634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26288 : Forces 14 118 11 [1,6,0,0,0,9,8,10,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26289 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step48635 : Forces 14 118 12 [1,6,0,0,0,9,8,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step48636 : Forces 14 118 12 [1,6,11,0,0,9,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48637 : Forces 14 118 12 [1,6,0,11,0,9,8,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step132825 : Forces 14 118 14 [1,6,0,0,11,9,8,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132826 : Forces 14 118 14 [1,6,13,0,11,9,8,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step160642 : Forces 14 118 15 [1,6,0,13,11,9,8,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160643 : Forces 14 118 15 [1,6,14,13,11,9,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step180720 : Forces 14 118 17 [1,6,0,13,11,9,8,14,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180721 : Forces 14 118 17 [1,6,16,13,11,9,8,14,4,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step180722 : Forces 14 118 17 [1,6,0,13,11,9,8,14,4,16,10,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173711 : Forces 14 118 16 [1,6,0,13,11,9,8,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160644 : Forces 14 118 15 [1,6,0,13,11,9,8,14,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173711
  decide +kernel

theorem step160645 : Forces 14 118 15 [1,6,0,13,11,9,8,0,4,14,10,2,3] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step132827 : Forces 14 118 14 [1,6,0,13,11,9,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160644⟩, True.intro⟩, step160645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132828 : Forces 14 118 14 [1,6,0,0,11,9,8,13,4,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132829 : Forces 14 118 14 [1,6,0,0,11,9,8,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86759 : Forces 14 118 13 [1,6,0,0,11,9,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132826⟩, step132827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132828⟩, True.intro⟩, step132829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48638 : Forces 14 118 12 [1,6,0,0,11,9,8,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86759
  decide +kernel

theorem step48639 : Forces 14 118 12 [1,6,0,0,0,9,8,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48640 : Forces 14 118 12 [1,6,0,0,0,9,8,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26290 : Forces 14 118 11 [1,6,0,0,0,9,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48636⟩, step48637⟩, step48638⟩, True.intro⟩, True.intro⟩, step48639⟩, True.intro⟩, step48640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13626 : Forces 14 118 10 [1,6,0,0,0,9,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26285⟩, step26286⟩, step26287⟩, True.intro⟩, True.intro⟩, step26288⟩, True.intro⟩, step26289⟩, step26290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13627 : Forces 14 118 10 [1,6,0,0,0,0,8,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(144,p 0xdb66a9235481aa3954d134518828c2),(360,p 0xdb66a92314814a3954cf34518828c2),(72,p 0xdb66a92294814a39344f2c518828c2),(1007,p 0x36a94a48f34b24318818c2),(72,p 0x36a94a48f2c924318818c2)] ?_
  decide +kernel

theorem step13628 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a9483954cf2c518828c2),(556,p 0xd9ab50d5a4a94839344f2c518828c2),(370,p 0xd9ab50d5a4a9483933cd2c418820c2),(185,p 0x34529418c6),(185,p 0x631818c6)] ?_
  decide +kernel

theorem step13629 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a9283933cd2c418820c2),(2,p 0x21081a59218c6)] ?_
  decide +kernel

theorem step13630 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step26291 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step26292 : Forces 14 118 11 [1,6,9,10,0,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26293 : Forces 14 118 11 [1,6,9,0,10,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(345,p 0x6db35491aa4154c931478c41862083102),(345,p 0x6db354918a4154c931468c41852082902),(689,p 0xdaa52924cf18c5162106)] ?_
  decide +kernel

theorem step26294 : Forces 14 118 11 [1,6,9,0,0,10,0,8,4,0,0,2,3] [] Required := by
  refine priced 9997 [(526,p 0x6db35491aa41528e62678c41862083102),(263,p 0x6d5294914a4131ce61a58841842082102),(790,p 0xdaa52924473986922106),(263,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step26295 : Forces 14 118 11 [1,6,9,0,0,0,10,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x6db354914a40a51c99e68a41852082902),(185,p 0x1b54a52479a58841842082102),(1481,p 0x6d529491e6922106),(1111,p 0xa5286962108)] ?_
  decide +kernel

theorem step26296 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,10,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad235682aaa678c41862083102),(1,p 0x6cd5a86ad235682aaa678c41852082902),(1,p 0x6cd5a86ad235682a9a268c41852082902),(1,p 0x1b2d6a2689a58841842082102),(1,p 0x226962108)] ?_
  decide +kernel

theorem step26297 : Forces 14 118 11 [1,6,9,0,0,0,0,8,4,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13631 : Forces 14 118 10 [1,6,9,0,0,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26292⟩, step26293⟩, step26294⟩, step26295⟩, True.intro⟩, True.intro⟩, step26296⟩, step26297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26298 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26299 : Forces 14 118 11 [1,6,10,9,0,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step26300 : Forces 14 118 11 [1,6,0,9,10,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa4154c9314418834618830c2),(2,p 0x6db354918a4154c9314398834518828c2),(1,p 0x1b54a52499e318a24318818c2),(1,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step48641 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48642 : Forces 14 118 12 [1,6,11,9,0,10,0,8,4,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48a520a92730f18a40c51852882942),(666,p 0x6d5294914a4131ce61a2948),(667,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step48643 : Forces 14 118 12 [1,6,0,9,11,10,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step132830 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step132831 : Forces 14 118 14 [1,6,13,9,0,10,11,8,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step132832 : Forces 14 118 14 [1,6,0,9,13,10,11,8,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step132833 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,13,0,2,3] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step160646 : Forces 14 118 15 [1,6,0,9,0,10,11,8,4,0,13,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160647 : Forces 14 118 15 [1,6,14,9,0,10,11,8,4,0,13,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step160648 : Forces 14 118 15 [1,6,0,9,14,10,11,8,4,0,13,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step160649 : Forces 14 118 15 [1,6,0,9,0,10,11,8,4,14,13,2,3] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step132834 : Forces 14 118 14 [1,6,0,9,0,10,11,8,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step160646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160647⟩, True.intro⟩, step160648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86760 : Forces 14 118 13 [1,6,0,9,0,10,11,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step132830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132831⟩, True.intro⟩, step132832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132833⟩, step132834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48644 : Forces 14 118 12 [1,6,0,9,0,10,11,8,4,0,0,2,3] [] Required := by
  refine advance 7 9 ?_ step86760
  decide +kernel

theorem step48645 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48646 : Forces 14 118 12 [1,6,0,9,0,10,0,8,4,0,11,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26301 : Forces 14 118 11 [1,6,0,9,0,10,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48642⟩, True.intro⟩, step48643⟩, True.intro⟩, step48644⟩, True.intro⟩, True.intro⟩, step48645⟩, step48646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26302 : Forces 14 118 11 [1,6,0,9,0,0,10,8,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51caa6394834518828c2),(1111,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step26303 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step26304 : Forces 14 118 11 [1,6,0,9,0,0,0,8,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step13632 : Forces 14 118 10 [1,6,0,9,0,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26299⟩, True.intro⟩, step26300⟩, step26301⟩, step26302⟩, True.intro⟩, True.intro⟩, step26303⟩, step26304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13633 : Forces 14 118 10 [1,6,0,0,9,0,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9235482a992628f34618830c2),(334,p 0xdb66a9235482a992628f34518828c2),(666,p 0x6d529492678c628b24318818c2)] ?_
  decide +kernel

theorem step26305 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step48647 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step48648 : Forces 14 118 12 [1,6,10,11,0,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10000 [(357,p 0x36d9aa48d520a9273131ca40c51862883142),(119,p 0x36d9aa48d520a92731118a40c51852882942),(1191,p 0x6d5294914a4131ce61a2948),(238,p 0xd94a50739c294a)] ?_
  decide +kernel

theorem step48649 : Forces 14 118 12 [1,6,10,0,11,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x36d9aa48d520a94730939478c41862083102),(1,p 0x36d9aa48d520a92730939478c41862083102),(1,p 0x36a94a4931ce6162106),(2,p 0x36a94a4911ce6122106)] ?_
  decide +kernel

theorem step48650 : Forces 14 118 12 [1,6,10,0,0,9,11,8,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e29462678c41862083102),(1111,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step48651 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48652 : Forces 14 118 12 [1,6,10,0,0,9,0,8,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26306 : Forces 14 118 11 [1,6,10,0,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48648⟩, step48649⟩, True.intro⟩, step48650⟩, True.intro⟩, True.intro⟩, step48651⟩, step48652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48653 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132835 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step132836 : Forces 14 118 14 [1,6,11,10,13,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939439c8),(666,p 0x6d529492639cc)] ?_
  decide +kernel

theorem step132837 : Forces 14 118 14 [1,6,11,10,0,9,13,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step132838 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,13,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step132839 : Forces 14 118 14 [1,6,11,10,0,9,0,8,4,0,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86761 : Forces 14 118 13 [1,6,11,10,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step132835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132836⟩, True.intro⟩, step132837⟩, True.intro⟩, True.intro⟩, step132838⟩, step132839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48654 : Forces 14 118 12 [1,6,11,10,0,9,0,8,4,0,0,2,3] [] Required := by
  refine advance 7 9 ?_ step86761
  decide +kernel

theorem step48655 : Forces 14 118 12 [1,6,0,10,11,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48656 : Forces 14 118 12 [1,6,0,10,0,9,11,8,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e294626394834518828c2),(1111,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48657 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48658 : Forces 14 118 12 [1,6,0,10,0,9,0,8,4,0,11,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26307 : Forces 14 118 11 [1,6,0,10,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48654⟩, True.intro⟩, step48655⟩, True.intro⟩, step48656⟩, True.intro⟩, True.intro⟩, step48657⟩, step48658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26308 : Forces 14 118 11 [1,6,0,0,10,9,0,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26309 : Forces 14 118 11 [1,6,0,0,0,9,10,8,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26310 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26311 : Forces 14 118 11 [1,6,0,0,0,9,0,8,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step13634 : Forces 14 118 10 [1,6,0,0,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26306⟩, step26307⟩, step26308⟩, True.intro⟩, step26309⟩, True.intro⟩, True.intro⟩, step26310⟩, step26311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13635 : Forces 14 118 10 [1,6,0,0,0,0,9,8,4,0,0,2,3] [] Required := by
  refine priced 10006 [(144,p 0xdb66a9235481aa3954d134518828c2),(360,p 0xdb66a92314814a3954cf34518828c2),(72,p 0xdb66a92294814a39344f2c518828c2),(1007,p 0x36a94a48f34b24318818c2),(72,p 0x36a94a48f2c924318818c2)] ?_
  decide +kernel

theorem step13636 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,9,0,2,3] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13637 : Forces 14 118 10 [1,6,0,0,0,0,0,8,4,0,9,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6cd5246a905534cf2c518828c2),(351,p 0x6cd52462905533cd2c518828c2),(1228,p 0x52943cd2c91c318818c2),(2105,p 0x1e6962108)] ?_
  decide +kernel

theorem step6452 : Forces 14 118 9 [1,6,0,0,0,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step13630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13631⟩, step13632⟩, step13633⟩, step13634⟩, step13635⟩, True.intro⟩, True.intro⟩, step13636⟩, step13637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6453 : Forces 14 118 9 [1,6,0,0,0,0,0,0,4,8,0,2,3] [] Required := by
  refine priced 10001 [(135,p 0x1b356a1ab49955544f34518828c2),(676,p 0x1b356a1ab49755344f34518828c2),(135,p 0x1b356a1ab4975533cd2c418820c2),(135,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step6454 : Forces 14 118 9 [1,6,0,0,0,0,0,0,4,0,8,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9aa4954d33cd2c418820c2),(2,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step1432 : Forces 14 118 7 [1,0,6,0,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa49555344d1883162882),(834,p 0x36a94a49344f34910830e1882)] ?_
  decide +kernel

end Pure14L118
