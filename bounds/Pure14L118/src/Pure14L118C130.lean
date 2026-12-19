import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25792 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25793 : Forces 14 118 11 [1,6,10,8,0,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step25794 : Forces 14 118 11 [1,6,0,8,10,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25795 : Forces 14 118 11 [1,6,0,8,0,9,10,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step47744 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step47745 : Forces 14 118 12 [1,6,11,8,0,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step47746 : Forces 14 118 12 [1,6,0,8,11,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86080 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86081 : Forces 14 118 13 [1,6,12,8,0,9,11,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86082 : Forces 14 118 13 [1,6,0,8,12,9,11,4,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step86083 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,12,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step86084 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step47747 : Forces 14 118 12 [1,6,0,8,0,9,11,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86081⟩, True.intro⟩, step86082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86083⟩, step86084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47748 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,11,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x366ad435691ab41528e626414834618830c2),(209,p 0x366ad435691ab41528e622394834618830c2),(833,p 0xd9ab51320e61e314824418820c2)] ?_
  decide +kernel

theorem step86085 : Forces 14 118 13 [1,6,0,8,0,9,0,4,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86086 : Forces 14 118 13 [1,6,12,8,0,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 20 [(3,p 0x36529229482641cc3462902946),(1,p 0x14a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step86087 : Forces 14 118 13 [1,6,0,8,12,9,0,4,10,0,11,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86088 : Forces 14 118 13 [1,6,0,8,0,9,12,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step86089 : Forces 14 118 13 [1,6,0,8,0,9,0,4,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step47749 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step86085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86086⟩, True.intro⟩, step86087⟩, True.intro⟩, step86088⟩, True.intro⟩, True.intro⟩, step86089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25796 : Forces 14 118 11 [1,6,0,8,0,9,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47745⟩, True.intro⟩, step47746⟩, True.intro⟩, step47747⟩, True.intro⟩, True.intro⟩, step47748⟩, step47749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25797 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step47750 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step47751 : Forces 14 118 12 [1,6,11,8,0,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step132595 : Forces 14 118 14 [1,6,0,8,11,9,0,4,0,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132596 : Forces 14 118 14 [1,6,13,8,11,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step160538 : Forces 14 118 15 [1,6,0,8,11,9,13,4,0,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160539 : Forces 14 118 15 [1,6,14,8,11,9,13,4,0,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step160540 : Forces 14 118 15 [1,6,0,8,11,9,13,4,14,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step160541 : Forces 14 118 15 [1,6,0,8,11,9,13,4,0,14,10,2,3] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step132597 : Forces 14 118 14 [1,6,0,8,11,9,13,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step160538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160540⟩, step160541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132598 : Forces 14 118 14 [1,6,0,8,11,9,0,4,13,0,10,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step132599 : Forces 14 118 14 [1,6,0,8,11,9,0,4,0,13,10,2,3] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step86090 : Forces 14 118 13 [1,6,0,8,11,9,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step132595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132597⟩, True.intro⟩, step132598⟩, step132599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47752 : Forces 14 118 12 [1,6,0,8,11,9,0,4,0,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86090
  decide +kernel

theorem step47753 : Forces 14 118 12 [1,6,0,8,0,9,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47754 : Forces 14 118 12 [1,6,0,8,0,9,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47755 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step25798 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47751⟩, True.intro⟩, step47752⟩, True.intro⟩, step47753⟩, True.intro⟩, step47754⟩, step47755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13493 : Forces 14 118 10 [1,6,0,8,0,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25793⟩, True.intro⟩, step25794⟩, True.intro⟩, step25795⟩, True.intro⟩, step25796⟩, step25797⟩, step25798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25799 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step25800 : Forces 14 118 11 [1,6,10,8,0,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(488,p 0x6db54a4a0524e4cf18a40a51852882942),(162,p 0x6db54a4a04a4e44f18a40a51852882942),(570,p 0xdb6a94940949c89e3148),(162,p 0xdb6a94940949c89a2948),(325,p 0xdaaa94940949c89a2948),(244,p 0x6d54c94a06962948)] ?_
  decide +kernel

theorem step47756 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47757 : Forces 14 118 12 [1,6,11,8,10,0,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step47758 : Forces 14 118 12 [1,6,0,8,10,11,9,4,0,0,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0x1b6db31281493894984a4a34518828c2),(667,p 0xdb6a94940949c4a4c2c418820c2),(333,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86091 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86092 : Forces 14 118 13 [1,6,12,8,10,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86093 : Forces 14 118 13 [1,6,0,8,10,12,9,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86094 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86095 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step47759 : Forces 14 118 12 [1,6,0,8,10,0,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86092⟩, True.intro⟩, True.intro⟩, step86093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86094⟩, step86095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47760 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad46cc4a0524e4c8314418834518828c2),(1,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step47761 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25801 : Forces 14 118 11 [1,6,0,8,10,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47757⟩, True.intro⟩, True.intro⟩, step47758⟩, True.intro⟩, True.intro⟩, step47759⟩, step47760⟩, step47761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25802 : Forces 14 118 11 [1,6,0,8,0,10,9,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step47762 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47763 : Forces 14 118 12 [1,6,11,8,0,0,9,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db294914a4113452902946),(1667,p 0x36a94a48a52089a2948)] ?_
  decide +kernel

theorem step86096 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86097 : Forces 14 118 13 [1,6,12,8,11,0,9,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step86098 : Forces 14 118 13 [1,6,0,8,11,12,9,4,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step86099 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86100 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step47764 : Forces 14 118 12 [1,6,0,8,11,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86097⟩, True.intro⟩, True.intro⟩, step86098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86099⟩, step86100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47765 : Forces 14 118 12 [1,6,0,8,0,11,9,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47766 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,11,0,2,3] [] Required := by
  refine priced 10004 [(488,p 0x366ad435691ab40b59caa6414834518828c2),(732,p 0x6cc5a889a294824418820c2),(731,p 0x34529418c6)] ?_
  decide +kernel

theorem step47767 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25803 : Forces 14 118 11 [1,6,0,8,0,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47763⟩, True.intro⟩, step47764⟩, step47765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47766⟩, step47767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25804 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49caa2414834518828c2),(833,p 0x6cd5a8a94940949c89e31482c418820c2)] ?_
  decide +kernel

theorem step25805 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step13494 : Forces 14 118 10 [1,6,0,8,0,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25800⟩, True.intro⟩, step25801⟩, step25802⟩, True.intro⟩, True.intro⟩, step25803⟩, step25804⟩, step25805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25806 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step25807 : Forces 14 118 11 [1,6,10,8,0,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x1b64a52452904d13462902946),(370,p 0x1b64a52452904cf3462902946),(370,p 0x1b54a52452904cf3452902946),(371,p 0x1b54a524529044f3452902946),(741,p 0x6d52949227962948)] ?_
  decide +kernel

theorem step25808 : Forces 14 118 11 [1,6,0,8,10,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 9997 [(298,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db35491aa4154c9314418834518828c2),(119,p 0x36a94a48a5209a2318a2c418820c2),(119,p 0x1b294a26318c24318818c2),(238,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step47768 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step47769 : Forces 14 118 12 [1,6,11,8,0,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step47770 : Forces 14 118 12 [1,6,0,8,11,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86101 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86102 : Forces 14 118 13 [1,6,12,8,0,10,11,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6d529491a2948)] ?_
  decide +kernel

theorem step86103 : Forces 14 118 13 [1,6,0,8,12,10,11,4,9,0,0,2,3] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86104 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step86105 : Forces 14 118 13 [1,6,0,8,0,10,11,4,9,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step47771 : Forces 14 118 12 [1,6,0,8,0,10,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86102⟩, True.intro⟩, step86103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86104⟩, step86105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47772 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step47773 : Forces 14 118 12 [1,6,0,8,0,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25809 : Forces 14 118 11 [1,6,0,8,0,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47769⟩, True.intro⟩, step47770⟩, True.intro⟩, step47771⟩, True.intro⟩, True.intro⟩, step47772⟩, step47773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47774 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47775 : Forces 14 118 12 [1,6,11,8,0,0,10,4,9,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db294914a4113452902946),(1667,p 0x36a94a48a52089a2948)] ?_
  decide +kernel

theorem step47776 : Forces 14 118 12 [1,6,0,8,11,0,10,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(692,p 0x36d9aa48d520528e4c9314418834518828c2),(377,p 0x6d5294922318a24418820c2),(63,p 0x1b54a524318c24418818c2),(126,p 0x6ca528318c24318818c2)] ?_
  decide +kernel

theorem step47777 : Forces 14 118 12 [1,6,0,8,0,11,10,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47778 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,11,0,2,3] [] Required := by
  refine priced 10004 [(488,p 0x366ad435691ab40b59caa6414834518828c2),(732,p 0x6cc5a889a294824418820c2),(731,p 0x34529418c6)] ?_
  decide +kernel

theorem step47779 : Forces 14 118 12 [1,6,0,8,0,0,10,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25810 : Forces 14 118 11 [1,6,0,8,0,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47775⟩, True.intro⟩, step47776⟩, step47777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47778⟩, step47779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25811 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step25812 : Forces 14 118 11 [1,6,0,8,0,0,0,4,9,0,10,2,3] [] Required := by
  refine priced 9998 [(735,p 0x366a9235482a9a2394834518828c2),(441,p 0x294a22696294824318818c2),(883,p 0x1134529418c6)] ?_
  decide +kernel

theorem step13495 : Forces 14 118 10 [1,6,0,8,0,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25807⟩, True.intro⟩, step25808⟩, step25809⟩, step25810⟩, True.intro⟩, True.intro⟩, step25811⟩, step25812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13496 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step25813 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step25814 : Forces 14 118 11 [1,6,10,8,0,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x5d32528226962948)] ?_
  decide +kernel

theorem step86106 : Forces 14 118 13 [1,6,0,8,10,0,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step86107 : Forces 14 118 13 [1,6,12,8,10,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step132600 : Forces 14 118 14 [1,6,0,8,10,12,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132601 : Forces 14 118 14 [1,6,13,8,10,12,0,4,0,0,9,2,3] [] Required := by
  refine priced 6 [(1,p 0xdaa52504c839839ca)] ?_
  decide +kernel

theorem step132602 : Forces 14 118 14 [1,6,0,8,10,12,13,4,0,0,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x36d9a940a49c4a4c34518828c2),(882,p 0x1b54a4a04a4e2c418820c2),(883,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step132603 : Forces 14 118 14 [1,6,0,8,10,12,0,4,13,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step132604 : Forces 14 118 14 [1,6,0,8,10,12,0,4,0,13,9,2,3] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step86108 : Forces 14 118 13 [1,6,0,8,10,12,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132602⟩, True.intro⟩, step132603⟩, step132604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86109 : Forces 14 118 13 [1,6,0,8,10,0,12,4,0,0,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x1b6cd4a0524e4c8314418834518828c2),(882,p 0x1b54a4a04a4e44731431882c418820c2),(883,p 0x2a992940631818c6)] ?_
  decide +kernel

theorem step86110 : Forces 14 118 13 [1,6,0,8,10,0,0,4,12,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa4154c8314398834518828c2),(1,p 0x294a22318c24318818c2),(2,p 0x529444631818c6)] ?_
  decide +kernel

theorem step86111 : Forces 14 118 13 [1,6,0,8,10,0,0,4,0,12,9,2,3] [] Required := by
  refine priced 10001 [(323,p 0xd9a94154c8314418834518828c2),(967,p 0xb94941344731431882c418820c2),(645,p 0x1e318c)] ?_
  decide +kernel

theorem step47780 : Forces 14 118 12 [1,6,0,8,10,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86107⟩, True.intro⟩, True.intro⟩, step86108⟩, step86109⟩, True.intro⟩, step86110⟩, step86111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25815 : Forces 14 118 11 [1,6,0,8,10,0,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47780
  decide +kernel

theorem step86112 : Forces 14 118 13 [1,6,0,8,0,10,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step86113 : Forces 14 118 13 [1,6,12,8,0,10,0,4,0,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step132605 : Forces 14 118 14 [1,6,0,8,12,10,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132606 : Forces 14 118 14 [1,6,13,8,12,10,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step173654 : Forces 14 118 16 [1,6,0,8,12,10,13,4,0,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step173655 : Forces 14 118 16 [1,6,15,8,12,10,13,4,0,0,9,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step180673 : Forces 14 118 17 [1,6,0,8,12,10,13,4,15,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180674 : Forces 14 118 17 [1,6,16,8,12,10,13,4,15,0,9,2,3] [] Required := by
  refine collision 1 5 5 9 42 ?_
  decide +kernel

theorem step180675 : Forces 14 118 17 [1,6,0,8,12,10,13,4,15,16,9,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step173656 : Forces 14 118 16 [1,6,0,8,12,10,13,4,15,0,9,2,3] [] Required := by
  refine splitGap ?_ step180673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180676 : Forces 14 118 17 [1,6,0,8,12,10,13,4,0,15,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step180677 : Forces 14 118 17 [1,6,16,8,12,10,13,4,0,15,9,2,3] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step180678 : Forces 14 118 17 [1,6,0,8,12,10,13,4,16,15,9,2,3] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step173657 : Forces 14 118 16 [1,6,0,8,12,10,13,4,0,15,9,2,3] [] Required := by
  refine splitGap ?_ step180676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160542 : Forces 14 118 15 [1,6,0,8,12,10,13,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step173654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173656⟩, step173657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132607 : Forces 14 118 14 [1,6,0,8,12,10,13,4,0,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160542
  decide +kernel

theorem step173658 : Forces 14 118 16 [1,6,0,8,12,10,0,4,13,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step173659 : Forces 14 118 16 [1,6,15,8,12,10,0,4,13,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step180679 : Forces 14 118 17 [1,6,0,8,12,10,15,4,13,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180680 : Forces 14 118 17 [1,6,16,8,12,10,15,4,13,0,9,2,3] [] Required := by
  refine collision 1 5 5 9 42 ?_
  decide +kernel

theorem step180681 : Forces 14 118 17 [1,6,0,8,12,10,15,4,13,16,9,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step173660 : Forces 14 118 16 [1,6,0,8,12,10,15,4,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step180679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173661 : Forces 14 118 16 [1,6,0,8,12,10,0,4,13,15,9,2,3] [] Required := by
  refine priced 10000 [(175,p 0xa92730839441c834518828c2),(351,p 0xa92730839439c834518828c2),(176,p 0x992730739439c82c518828c2),(351,p 0x4c839839ca24418820c2),(175,p 0x2641cc24418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step160543 : Forces 14 118 15 [1,6,0,8,12,10,0,4,13,0,9,2,3] [] Required := by
  refine splitGap ?_ step173658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173660⟩, True.intro⟩, True.intro⟩, step173661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132608 : Forces 14 118 14 [1,6,0,8,12,10,0,4,13,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160543
  decide +kernel

theorem step132609 : Forces 14 118 14 [1,6,0,8,12,10,0,4,0,13,9,2,3] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step86114 : Forces 14 118 13 [1,6,0,8,12,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132607⟩, True.intro⟩, step132608⟩, step132609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86115 : Forces 14 118 13 [1,6,0,8,0,10,12,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step86116 : Forces 14 118 13 [1,6,0,8,0,10,0,4,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step86117 : Forces 14 118 13 [1,6,0,8,0,10,0,4,0,12,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step47781 : Forces 14 118 12 [1,6,0,8,0,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86113⟩, True.intro⟩, step86114⟩, True.intro⟩, step86115⟩, True.intro⟩, step86116⟩, step86117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25816 : Forces 14 118 11 [1,6,0,8,0,10,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47781
  decide +kernel

theorem step25817 : Forces 14 118 11 [1,6,0,8,0,0,10,4,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25818 : Forces 14 118 11 [1,6,0,8,0,0,0,4,10,0,9,2,3] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step25819 : Forces 14 118 11 [1,6,0,8,0,0,0,4,0,10,9,2,3] [] Required := by
  refine priced 10002 [(357,p 0x1b35282a9a2394834518828c2),(357,p 0x1729282689e314824418820c2),(357,p 0x1529282689e314824418820c2),(358,p 0x1529282289a314824418820c2),(357,p 0x79a294a),(357,p 0x739c294a),(357,p 0x294a)] ?_
  decide +kernel

theorem step13497 : Forces 14 118 10 [1,6,0,8,0,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25814⟩, True.intro⟩, step25815⟩, step25816⟩, step25817⟩, True.intro⟩, step25818⟩, step25819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13498 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
