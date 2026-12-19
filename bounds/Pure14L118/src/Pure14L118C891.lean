import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39735 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step39736 : Forces 14 118 11 [1,6,10,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step76071 : Forces 14 118 12 [1,6,0,9,10,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step76072 : Forces 14 118 12 [1,6,11,9,10,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step76073 : Forces 14 118 12 [1,6,0,9,10,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step76074 : Forces 14 118 12 [1,6,0,9,10,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123939 : Forces 14 118 13 [1,6,0,9,10,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123940 : Forces 14 118 13 [1,6,12,9,10,8,0,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123941 : Forces 14 118 13 [1,6,0,9,10,8,12,4,0,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123942 : Forces 14 118 13 [1,6,0,9,10,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step156192 : Forces 14 118 14 [1,6,0,9,10,8,0,4,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156193 : Forces 14 118 14 [1,6,13,9,10,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step156194 : Forces 14 118 14 [1,6,0,9,10,8,13,4,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156195 : Forces 14 118 14 [1,6,0,9,10,8,0,4,13,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123943 : Forces 14 118 13 [1,6,0,9,10,8,0,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step156192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156194⟩, True.intro⟩, step156195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76075 : Forces 14 118 12 [1,6,0,9,10,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123941⟩, True.intro⟩, step123942⟩, True.intro⟩, step123943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123944 : Forces 14 118 13 [1,6,0,9,10,8,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123945 : Forces 14 118 13 [1,6,12,9,10,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123946 : Forces 14 118 13 [1,6,0,9,10,8,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123947 : Forces 14 118 13 [1,6,0,9,10,8,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step156196 : Forces 14 118 14 [1,6,0,9,10,8,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156197 : Forces 14 118 14 [1,6,13,9,10,8,0,4,0,12,11,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step179716 : Forces 14 118 16 [1,6,0,9,10,8,13,4,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step179717 : Forces 14 118 16 [1,6,15,9,10,8,13,4,0,12,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step179718 : Forces 14 118 16 [1,6,0,9,10,8,13,4,15,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step171538 : Forces 14 118 15 [1,6,0,9,10,8,13,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156198 : Forces 14 118 14 [1,6,0,9,10,8,13,4,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171538
  decide +kernel

theorem step156199 : Forces 14 118 14 [1,6,0,9,10,8,0,4,13,12,11,3,2] [] Required := by
  refine priced 9998 [(417,p 0xa92730939441c834618830c2),(416,p 0x992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step123948 : Forces 14 118 13 [1,6,0,9,10,8,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step156196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156198⟩, True.intro⟩, step156199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76076 : Forces 14 118 12 [1,6,0,9,10,8,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123946⟩, True.intro⟩, step123947⟩, step123948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39737 : Forces 14 118 11 [1,6,0,9,10,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76073⟩, True.intro⟩, step76074⟩, step76075⟩, step76076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39738 : Forces 14 118 11 [1,6,0,9,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step76077 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step123949 : Forces 14 118 13 [1,6,11,9,0,8,0,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step123950 : Forces 14 118 13 [1,6,11,9,12,8,0,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step123951 : Forces 14 118 13 [1,6,11,9,0,8,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step123952 : Forces 14 118 13 [1,6,11,9,0,8,0,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step123953 : Forces 14 118 13 [1,6,11,9,0,8,0,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76078 : Forces 14 118 12 [1,6,11,9,0,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123950⟩, True.intro⟩, step123951⟩, True.intro⟩, True.intro⟩, step123952⟩, step123953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76079 : Forces 14 118 12 [1,6,0,9,11,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123954 : Forces 14 118 13 [1,6,0,9,0,8,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123955 : Forces 14 118 13 [1,6,12,9,0,8,11,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123956 : Forces 14 118 13 [1,6,0,9,12,8,11,4,10,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123957 : Forces 14 118 13 [1,6,0,9,0,8,11,4,10,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step123958 : Forces 14 118 13 [1,6,0,9,0,8,11,4,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76080 : Forces 14 118 12 [1,6,0,9,0,8,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123955⟩, True.intro⟩, step123956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123957⟩, step123958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76081 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76082 : Forces 14 118 12 [1,6,0,9,0,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39739 : Forces 14 118 11 [1,6,0,9,0,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76078⟩, True.intro⟩, step76079⟩, True.intro⟩, step76080⟩, True.intro⟩, True.intro⟩, step76081⟩, step76082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76083 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step123959 : Forces 14 118 13 [1,6,11,9,0,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step123960 : Forces 14 118 13 [1,6,11,9,12,8,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step123961 : Forces 14 118 13 [1,6,11,9,0,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123962 : Forces 14 118 13 [1,6,11,9,0,8,0,4,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step123963 : Forces 14 118 13 [1,6,11,9,0,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step76084 : Forces 14 118 12 [1,6,11,9,0,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123960⟩, True.intro⟩, step123961⟩, True.intro⟩, step123962⟩, True.intro⟩, step123963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123964 : Forces 14 118 13 [1,6,0,9,11,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123965 : Forces 14 118 13 [1,6,12,9,11,8,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123966 : Forces 14 118 13 [1,6,0,9,11,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123967 : Forces 14 118 13 [1,6,0,9,11,8,0,4,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step156200 : Forces 14 118 14 [1,6,0,9,11,8,0,4,0,10,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156201 : Forces 14 118 14 [1,6,13,9,11,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step156202 : Forces 14 118 14 [1,6,0,9,11,8,13,4,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step156203 : Forces 14 118 14 [1,6,0,9,11,8,0,4,13,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123968 : Forces 14 118 13 [1,6,0,9,11,8,0,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step156200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156202⟩, True.intro⟩, step156203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76085 : Forces 14 118 12 [1,6,0,9,11,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123966⟩, True.intro⟩, step123967⟩, True.intro⟩, step123968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123969 : Forces 14 118 13 [1,6,0,9,0,8,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123970 : Forces 14 118 13 [1,6,12,9,0,8,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123971 : Forces 14 118 13 [1,6,0,9,12,8,11,4,0,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123972 : Forces 14 118 13 [1,6,0,9,0,8,11,4,12,10,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step123973 : Forces 14 118 13 [1,6,0,9,0,8,11,4,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step76086 : Forces 14 118 12 [1,6,0,9,0,8,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123970⟩, True.intro⟩, step123971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123972⟩, True.intro⟩, step123973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76087 : Forces 14 118 12 [1,6,0,9,0,8,0,4,11,10,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76088 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step39740 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76084⟩, True.intro⟩, step76085⟩, True.intro⟩, step76086⟩, True.intro⟩, step76087⟩, True.intro⟩, step76088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76089 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76090 : Forces 14 118 12 [1,6,11,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step123974 : Forces 14 118 13 [1,6,0,9,11,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123975 : Forces 14 118 13 [1,6,12,9,11,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123976 : Forces 14 118 13 [1,6,0,9,11,8,12,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171539 : Forces 14 118 15 [1,6,0,9,11,8,0,4,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step171540 : Forces 14 118 15 [1,6,14,9,11,8,0,4,12,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step171541 : Forces 14 118 15 [1,6,0,9,11,8,14,4,12,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step171542 : Forces 14 118 15 [1,6,0,9,11,8,0,4,12,14,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step156204 : Forces 14 118 14 [1,6,0,9,11,8,0,4,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step171539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171541⟩, True.intro⟩, True.intro⟩, step171542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123977 : Forces 14 118 13 [1,6,0,9,11,8,0,4,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156204
  decide +kernel

theorem step171543 : Forces 14 118 15 [1,6,0,9,11,8,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171544 : Forces 14 118 15 [1,6,14,9,11,8,0,4,0,12,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step171545 : Forces 14 118 15 [1,6,0,9,11,8,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step171546 : Forces 14 118 15 [1,6,0,9,11,8,0,4,14,12,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step156205 : Forces 14 118 14 [1,6,0,9,11,8,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171545⟩, True.intro⟩, step171546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123978 : Forces 14 118 13 [1,6,0,9,11,8,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156205
  decide +kernel

theorem step76091 : Forces 14 118 12 [1,6,0,9,11,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123976⟩, True.intro⟩, step123977⟩, step123978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76092 : Forces 14 118 12 [1,6,0,9,0,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76093 : Forces 14 118 12 [1,6,0,9,0,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76094 : Forces 14 118 12 [1,6,0,9,0,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step39741 : Forces 14 118 11 [1,6,0,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76090⟩, True.intro⟩, step76091⟩, True.intro⟩, step76092⟩, True.intro⟩, step76093⟩, step76094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21320 : Forces 14 118 10 [1,6,0,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39736⟩, True.intro⟩, step39737⟩, True.intro⟩, step39738⟩, True.intro⟩, step39739⟩, step39740⟩, step39741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39742 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step39743 : Forces 14 118 11 [1,6,10,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step76095 : Forces 14 118 12 [1,6,0,10,9,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step76096 : Forces 14 118 12 [1,6,11,10,9,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step76097 : Forces 14 118 12 [1,6,0,10,9,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step76098 : Forces 14 118 12 [1,6,0,10,9,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123979 : Forces 14 118 13 [1,6,0,10,9,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123980 : Forces 14 118 13 [1,6,12,10,9,8,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123981 : Forces 14 118 13 [1,6,0,10,9,8,12,4,0,11,0,3,2] [] Required := by
  refine priced 9997 [(444,p 0xd9ab51b352814938a4984a4a34618830c2),(667,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123982 : Forces 14 118 13 [1,6,0,10,9,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step123983 : Forces 14 118 13 [1,6,0,10,9,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76099 : Forces 14 118 12 [1,6,0,10,9,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123981⟩, True.intro⟩, step123982⟩, True.intro⟩, step123983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123984 : Forces 14 118 13 [1,6,0,10,9,8,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123985 : Forces 14 118 13 [1,6,12,10,9,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123986 : Forces 14 118 13 [1,6,0,10,9,8,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123987 : Forces 14 118 13 [1,6,0,10,9,8,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step156206 : Forces 14 118 14 [1,6,0,10,9,8,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156207 : Forces 14 118 14 [1,6,13,10,9,8,0,4,0,12,11,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step156208 : Forces 14 118 14 [1,6,0,10,9,8,13,4,0,12,11,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step156209 : Forces 14 118 14 [1,6,0,10,9,8,0,4,13,12,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123988 : Forces 14 118 13 [1,6,0,10,9,8,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step156206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156208⟩, True.intro⟩, step156209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76100 : Forces 14 118 12 [1,6,0,10,9,8,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123986⟩, True.intro⟩, step123987⟩, step123988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39744 : Forces 14 118 11 [1,6,0,10,9,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76097⟩, True.intro⟩, step76098⟩, step76099⟩, step76100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39745 : Forces 14 118 11 [1,6,0,0,9,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step76101 : Forces 14 118 12 [1,6,0,0,9,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step76102 : Forces 14 118 12 [1,6,11,0,9,8,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step76103 : Forces 14 118 12 [1,6,0,11,9,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76104 : Forces 14 118 12 [1,6,0,0,9,8,11,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76105 : Forces 14 118 12 [1,6,0,0,9,8,0,4,10,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76106 : Forces 14 118 12 [1,6,0,0,9,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39746 : Forces 14 118 11 [1,6,0,0,9,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76102⟩, step76103⟩, True.intro⟩, True.intro⟩, step76104⟩, True.intro⟩, True.intro⟩, step76105⟩, step76106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76107 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76108 : Forces 14 118 12 [1,6,11,0,9,8,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step123989 : Forces 14 118 13 [1,6,0,11,9,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123990 : Forces 14 118 13 [1,6,12,11,9,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cc4a0a92730839441c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step123991 : Forces 14 118 13 [1,6,0,11,9,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123992 : Forces 14 118 13 [1,6,0,11,9,8,0,4,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step123993 : Forces 14 118 13 [1,6,0,11,9,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76109 : Forces 14 118 12 [1,6,0,11,9,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123991⟩, True.intro⟩, step123992⟩, True.intro⟩, step123993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123994 : Forces 14 118 13 [1,6,0,0,9,8,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123995 : Forces 14 118 13 [1,6,12,0,9,8,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123996 : Forces 14 118 13 [1,6,0,12,9,8,11,4,0,10,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0xd9ab51b312814938a4984a4a34518828c2),(244,p 0x6cd5a8a94940a49c4a4c2c418820c2),(975,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123997 : Forces 14 118 13 [1,6,0,0,9,8,11,4,12,10,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step123998 : Forces 14 118 13 [1,6,0,0,9,8,11,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76110 : Forces 14 118 12 [1,6,0,0,9,8,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123995⟩, step123996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123997⟩, True.intro⟩, step123998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76111 : Forces 14 118 12 [1,6,0,0,9,8,0,4,11,10,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step76112 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,10,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39747 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76108⟩, step76109⟩, True.intro⟩, True.intro⟩, step76110⟩, True.intro⟩, step76111⟩, True.intro⟩, step76112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76113 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76114 : Forces 14 118 12 [1,6,11,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step123999 : Forces 14 118 13 [1,6,0,11,9,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124000 : Forces 14 118 13 [1,6,12,11,9,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x6d529282241cc),(1,p 0x55325282239cc),(1,p 0x154c94a039ce)] ?_
  decide +kernel

theorem step124001 : Forces 14 118 13 [1,6,0,11,9,8,12,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step124002 : Forces 14 118 13 [1,6,0,11,9,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step171547 : Forces 14 118 15 [1,6,0,11,9,8,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171548 : Forces 14 118 15 [1,6,14,11,9,8,0,4,0,12,10,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171549 : Forces 14 118 15 [1,6,0,11,9,8,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step171550 : Forces 14 118 15 [1,6,0,11,9,8,0,4,14,12,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step156210 : Forces 14 118 14 [1,6,0,11,9,8,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171549⟩, True.intro⟩, step171550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124003 : Forces 14 118 13 [1,6,0,11,9,8,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156210
  decide +kernel

theorem step76115 : Forces 14 118 12 [1,6,0,11,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124001⟩, True.intro⟩, step124002⟩, step124003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76116 : Forces 14 118 12 [1,6,0,0,9,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76117 : Forces 14 118 12 [1,6,0,0,9,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76118 : Forces 14 118 12 [1,6,0,0,9,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step39748 : Forces 14 118 11 [1,6,0,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76114⟩, step76115⟩, True.intro⟩, True.intro⟩, step76116⟩, True.intro⟩, step76117⟩, step76118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21321 : Forces 14 118 10 [1,6,0,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39743⟩, step39744⟩, True.intro⟩, True.intro⟩, step39745⟩, True.intro⟩, step39746⟩, step39747⟩, step39748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21322 : Forces 14 118 10 [1,6,0,0,0,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
