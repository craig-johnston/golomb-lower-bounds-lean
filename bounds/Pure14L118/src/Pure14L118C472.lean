import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32428 : Forces 14 118 11 [1,3,0,0,0,9,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step32429 : Forces 14 118 11 [1,3,10,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step60930 : Forces 14 118 12 [1,3,0,10,0,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60931 : Forces 14 118 12 [1,3,11,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105199 : Forces 14 118 13 [1,3,0,10,11,9,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105200 : Forces 14 118 13 [1,3,12,10,11,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105201 : Forces 14 118 13 [1,3,0,10,11,9,6,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step105202 : Forces 14 118 13 [1,3,0,10,11,9,6,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step145061 : Forces 14 118 14 [1,3,0,10,11,9,6,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145062 : Forces 14 118 14 [1,3,13,10,11,9,6,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145063 : Forces 14 118 14 [1,3,0,10,11,9,6,13,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step145064 : Forces 14 118 14 [1,3,0,10,11,9,6,0,8,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step105203 : Forces 14 118 13 [1,3,0,10,11,9,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step145061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145063⟩, True.intro⟩, step145064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60932 : Forces 14 118 12 [1,3,0,10,11,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105201⟩, True.intro⟩, step105202⟩, step105203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105204 : Forces 14 118 13 [1,3,0,10,0,9,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105205 : Forces 14 118 13 [1,3,12,10,0,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step145065 : Forces 14 118 14 [1,3,0,10,12,9,6,11,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145066 : Forces 14 118 14 [1,3,13,10,12,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145067 : Forces 14 118 14 [1,3,0,10,12,9,6,11,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step166330 : Forces 14 118 15 [1,3,0,10,12,9,6,11,8,0,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166331 : Forces 14 118 15 [1,3,14,10,12,9,6,11,8,0,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166332 : Forces 14 118 15 [1,3,0,10,12,9,6,11,8,14,13,5,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step145068 : Forces 14 118 14 [1,3,0,10,12,9,6,11,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step166330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105206 : Forces 14 118 13 [1,3,0,10,12,9,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145067⟩, step145068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145069 : Forces 14 118 14 [1,3,0,10,0,9,6,11,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145070 : Forces 14 118 14 [1,3,13,10,0,9,6,11,8,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145071 : Forces 14 118 14 [1,3,0,10,13,9,6,11,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145072 : Forces 14 118 14 [1,3,0,10,0,9,6,11,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105207 : Forces 14 118 13 [1,3,0,10,0,9,6,11,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145070⟩, True.intro⟩, step145071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105208 : Forces 14 118 13 [1,3,0,10,0,9,6,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60933 : Forces 14 118 12 [1,3,0,10,0,9,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105205⟩, True.intro⟩, step105206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105207⟩, step105208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105209 : Forces 14 118 13 [1,3,0,10,0,9,6,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105210 : Forces 14 118 13 [1,3,12,10,0,9,6,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105211 : Forces 14 118 13 [1,3,0,10,12,9,6,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145073 : Forces 14 118 14 [1,3,0,10,0,9,6,12,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145074 : Forces 14 118 14 [1,3,13,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step145075 : Forces 14 118 14 [1,3,0,10,13,9,6,12,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145076 : Forces 14 118 14 [1,3,0,10,0,9,6,12,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105212 : Forces 14 118 13 [1,3,0,10,0,9,6,12,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step145073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145074⟩, True.intro⟩, step145075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105213 : Forces 14 118 13 [1,3,0,10,0,9,6,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60934 : Forces 14 118 12 [1,3,0,10,0,9,6,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105210⟩, True.intro⟩, step105211⟩, True.intro⟩, True.intro⟩, step105212⟩, True.intro⟩, True.intro⟩, step105213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105214 : Forces 14 118 13 [1,3,0,10,0,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105215 : Forces 14 118 13 [1,3,12,10,0,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145077 : Forces 14 118 14 [1,3,0,10,12,9,6,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145078 : Forces 14 118 14 [1,3,13,10,12,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145079 : Forces 14 118 14 [1,3,0,10,12,9,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step145080 : Forces 14 118 14 [1,3,0,10,12,9,6,0,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step105216 : Forces 14 118 13 [1,3,0,10,12,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step145077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145079⟩, True.intro⟩, step145080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105217 : Forces 14 118 13 [1,3,0,10,0,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105218 : Forces 14 118 13 [1,3,0,10,0,9,6,0,8,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60935 : Forces 14 118 12 [1,3,0,10,0,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105215⟩, True.intro⟩, step105216⟩, True.intro⟩, True.intro⟩, step105217⟩, True.intro⟩, step105218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32430 : Forces 14 118 11 [1,3,0,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60931⟩, True.intro⟩, step60932⟩, True.intro⟩, True.intro⟩, step60933⟩, True.intro⟩, step60934⟩, step60935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60936 : Forces 14 118 12 [1,3,0,0,10,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step60937 : Forces 14 118 12 [1,3,11,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105219 : Forces 14 118 13 [1,3,0,11,10,9,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step105220 : Forces 14 118 13 [1,3,12,11,10,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145081 : Forces 14 118 14 [1,3,0,11,10,9,6,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145082 : Forces 14 118 14 [1,3,13,11,10,9,6,12,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145083 : Forces 14 118 14 [1,3,0,11,10,9,6,12,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145084 : Forces 14 118 14 [1,3,0,11,10,9,6,12,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105221 : Forces 14 118 13 [1,3,0,11,10,9,6,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145083⟩, step145084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105222 : Forces 14 118 13 [1,3,0,11,10,9,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105223 : Forces 14 118 13 [1,3,0,11,10,9,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60938 : Forces 14 118 12 [1,3,0,11,10,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105221⟩, True.intro⟩, step105222⟩, step105223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60939 : Forces 14 118 12 [1,3,0,0,10,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step60940 : Forces 14 118 12 [1,3,0,0,10,9,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step105224 : Forces 14 118 13 [1,3,0,0,10,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105225 : Forces 14 118 13 [1,3,12,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145085 : Forces 14 118 14 [1,3,0,12,10,9,6,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145086 : Forces 14 118 14 [1,3,13,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145087 : Forces 14 118 14 [1,3,0,12,10,9,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step145088 : Forces 14 118 14 [1,3,0,12,10,9,6,0,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step105226 : Forces 14 118 13 [1,3,0,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step145085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145087⟩, True.intro⟩, step145088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105227 : Forces 14 118 13 [1,3,0,0,10,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step145089 : Forces 14 118 14 [1,3,0,0,10,9,6,0,8,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step145090 : Forces 14 118 14 [1,3,13,0,10,9,6,0,8,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145091 : Forces 14 118 14 [1,3,0,13,10,9,6,0,8,12,11,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step145092 : Forces 14 118 14 [1,3,0,0,10,9,6,13,8,12,11,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step105228 : Forces 14 118 13 [1,3,0,0,10,9,6,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step145089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145090⟩, step145091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60941 : Forces 14 118 12 [1,3,0,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105225⟩, step105226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105227⟩, True.intro⟩, step105228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32431 : Forces 14 118 11 [1,3,0,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60937⟩, step60938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60939⟩, True.intro⟩, step60940⟩, step60941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60942 : Forces 14 118 12 [1,3,0,0,0,9,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60943 : Forces 14 118 12 [1,3,11,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105229 : Forces 14 118 13 [1,3,0,11,0,9,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105230 : Forces 14 118 13 [1,3,12,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145093 : Forces 14 118 14 [1,3,0,11,12,9,6,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145094 : Forces 14 118 14 [1,3,13,11,12,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step145095 : Forces 14 118 14 [1,3,0,11,12,9,6,10,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145096 : Forces 14 118 14 [1,3,0,11,12,9,6,10,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105231 : Forces 14 118 13 [1,3,0,11,12,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145095⟩, step145096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145097 : Forces 14 118 14 [1,3,0,11,0,9,6,10,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145098 : Forces 14 118 14 [1,3,13,11,0,9,6,10,8,12,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step145099 : Forces 14 118 14 [1,3,0,11,13,9,6,10,8,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step145100 : Forces 14 118 14 [1,3,0,11,0,9,6,10,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105232 : Forces 14 118 13 [1,3,0,11,0,9,6,10,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145098⟩, True.intro⟩, step145099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145101 : Forces 14 118 14 [1,3,0,11,0,9,6,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145102 : Forces 14 118 14 [1,3,13,11,0,9,6,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145103 : Forces 14 118 14 [1,3,0,11,13,9,6,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step145104 : Forces 14 118 14 [1,3,0,11,0,9,6,10,8,13,12,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step105233 : Forces 14 118 13 [1,3,0,11,0,9,6,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step145101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145102⟩, True.intro⟩, step145103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60944 : Forces 14 118 12 [1,3,0,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105230⟩, True.intro⟩, step105231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105232⟩, step105233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105234 : Forces 14 118 13 [1,3,0,0,11,9,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step105235 : Forces 14 118 13 [1,3,12,0,11,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145105 : Forces 14 118 14 [1,3,0,12,11,9,6,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145106 : Forces 14 118 14 [1,3,13,12,11,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145107 : Forces 14 118 14 [1,3,0,12,11,9,6,10,8,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step145108 : Forces 14 118 14 [1,3,0,12,11,9,6,10,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105236 : Forces 14 118 13 [1,3,0,12,11,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145107⟩, step145108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105237 : Forces 14 118 13 [1,3,0,0,11,9,6,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105238 : Forces 14 118 13 [1,3,0,0,11,9,6,10,8,0,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step60945 : Forces 14 118 12 [1,3,0,0,11,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105235⟩, step105236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105237⟩, step105238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105239 : Forces 14 118 13 [1,3,0,0,0,9,6,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105240 : Forces 14 118 13 [1,3,12,0,0,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145109 : Forces 14 118 14 [1,3,0,12,0,9,6,10,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145110 : Forces 14 118 14 [1,3,13,12,0,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step145111 : Forces 14 118 14 [1,3,0,12,13,9,6,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step145112 : Forces 14 118 14 [1,3,0,12,0,9,6,10,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105241 : Forces 14 118 13 [1,3,0,12,0,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step145109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145110⟩, True.intro⟩, step145111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105242 : Forces 14 118 13 [1,3,0,0,12,9,6,10,8,11,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48f2c518828c2),(2,p 0x1b356a16b48d24418820c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step105243 : Forces 14 118 13 [1,3,0,0,0,9,6,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60946 : Forces 14 118 12 [1,3,0,0,0,9,6,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105240⟩, step105241⟩, step105242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60947 : Forces 14 118 12 [1,3,0,0,0,9,6,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32432 : Forces 14 118 11 [1,3,0,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60943⟩, step60944⟩, step60945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60946⟩, step60947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60948 : Forces 14 118 12 [1,3,0,0,0,9,6,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step60949 : Forces 14 118 12 [1,3,11,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105244 : Forces 14 118 13 [1,3,0,11,0,9,6,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105245 : Forces 14 118 13 [1,3,12,11,0,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105246 : Forces 14 118 13 [1,3,0,11,12,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105247 : Forces 14 118 13 [1,3,0,11,0,9,6,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105248 : Forces 14 118 13 [1,3,0,11,0,9,6,0,8,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60950 : Forces 14 118 12 [1,3,0,11,0,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105245⟩, True.intro⟩, step105246⟩, True.intro⟩, True.intro⟩, step105247⟩, True.intro⟩, True.intro⟩, step105248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105249 : Forces 14 118 13 [1,3,0,0,11,9,6,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step105250 : Forces 14 118 13 [1,3,12,0,11,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105251 : Forces 14 118 13 [1,3,0,12,11,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105252 : Forces 14 118 13 [1,3,0,0,11,9,6,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105253 : Forces 14 118 13 [1,3,0,0,11,9,6,0,8,10,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x15250710830d24418820c2)] ?_
  decide +kernel

theorem step60951 : Forces 14 118 12 [1,3,0,0,11,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105250⟩, step105251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105252⟩, True.intro⟩, True.intro⟩, step105253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105254 : Forces 14 118 13 [1,3,0,0,0,9,6,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105255 : Forces 14 118 13 [1,3,12,0,0,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145113 : Forces 14 118 14 [1,3,0,12,0,9,6,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145114 : Forces 14 118 14 [1,3,13,12,0,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step145115 : Forces 14 118 14 [1,3,0,12,13,9,6,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step145116 : Forces 14 118 14 [1,3,0,12,0,9,6,11,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105256 : Forces 14 118 13 [1,3,0,12,0,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step145113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145114⟩, True.intro⟩, step145115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105257 : Forces 14 118 13 [1,3,0,0,12,9,6,11,8,10,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step105258 : Forces 14 118 13 [1,3,0,0,0,9,6,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60952 : Forces 14 118 12 [1,3,0,0,0,9,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105255⟩, step105256⟩, step105257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60953 : Forces 14 118 12 [1,3,0,0,0,9,6,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32433 : Forces 14 118 11 [1,3,0,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step60948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60949⟩, step60950⟩, step60951⟩, True.intro⟩, True.intro⟩, step60952⟩, True.intro⟩, True.intro⟩, step60953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32434 : Forces 14 118 11 [1,3,0,0,0,9,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17460 : Forces 14 118 10 [1,3,0,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32429⟩, step32430⟩, step32431⟩, True.intro⟩, True.intro⟩, step32432⟩, True.intro⟩, step32433⟩, step32434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32435 : Forces 14 118 11 [1,3,0,0,0,0,6,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step32436 : Forces 14 118 11 [1,3,10,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x1b5ca52479a58841842082102),(1,p 0x1954a5247962108),(1,p 0x1754a5247962108),(1,p 0x5ca5286962108)] ?_
  decide +kernel

theorem step60954 : Forces 14 118 12 [1,3,0,10,0,0,6,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60955 : Forces 14 118 12 [1,3,11,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105259 : Forces 14 118 13 [1,3,0,10,11,0,6,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105260 : Forces 14 118 13 [1,3,12,10,11,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105261 : Forces 14 118 13 [1,3,0,10,11,12,6,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step105262 : Forces 14 118 13 [1,3,0,10,11,0,6,9,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105263 : Forces 14 118 13 [1,3,0,10,11,0,6,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60956 : Forces 14 118 12 [1,3,0,10,11,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105260⟩, True.intro⟩, True.intro⟩, step105261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105262⟩, step105263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60957 : Forces 14 118 12 [1,3,0,10,0,11,6,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step105264 : Forces 14 118 13 [1,3,0,10,0,0,6,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105265 : Forces 14 118 13 [1,3,12,10,0,0,6,9,8,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105266 : Forces 14 118 13 [1,3,0,10,12,0,6,9,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step145117 : Forces 14 118 14 [1,3,0,10,0,12,6,9,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145118 : Forces 14 118 14 [1,3,13,10,0,12,6,9,8,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145119 : Forces 14 118 14 [1,3,0,10,13,12,6,9,8,11,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step145120 : Forces 14 118 14 [1,3,0,10,0,12,6,9,8,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105267 : Forces 14 118 13 [1,3,0,10,0,12,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step145117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145118⟩, True.intro⟩, step145119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105268 : Forces 14 118 13 [1,3,0,10,0,0,6,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60958 : Forces 14 118 12 [1,3,0,10,0,0,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105265⟩, True.intro⟩, step105266⟩, step105267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105269 : Forces 14 118 13 [1,3,0,10,0,0,6,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105270 : Forces 14 118 13 [1,3,12,10,0,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145121 : Forces 14 118 14 [1,3,0,10,12,0,6,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145122 : Forces 14 118 14 [1,3,13,10,12,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step166333 : Forces 14 118 15 [1,3,0,10,12,13,6,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step166334 : Forces 14 118 15 [1,3,14,10,12,13,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step166335 : Forces 14 118 15 [1,3,0,10,12,13,6,9,8,14,11,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145123 : Forces 14 118 14 [1,3,0,10,12,13,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step166333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145124 : Forces 14 118 14 [1,3,0,10,12,0,6,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step105271 : Forces 14 118 13 [1,3,0,10,12,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step145121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145122⟩, True.intro⟩, True.intro⟩, step145123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105272 : Forces 14 118 13 [1,3,0,10,0,12,6,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105273 : Forces 14 118 13 [1,3,0,10,0,0,6,9,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step60959 : Forces 14 118 12 [1,3,0,10,0,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105270⟩, True.intro⟩, step105271⟩, step105272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32437 : Forces 14 118 11 [1,3,0,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60955⟩, True.intro⟩, step60956⟩, step60957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60958⟩, step60959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60960 : Forces 14 118 12 [1,3,0,0,10,0,6,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step60961 : Forces 14 118 12 [1,3,11,0,10,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105274 : Forces 14 118 13 [1,3,0,11,10,0,6,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step105275 : Forces 14 118 13 [1,3,12,11,10,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step145125 : Forces 14 118 14 [1,3,0,11,10,12,6,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145126 : Forces 14 118 14 [1,3,13,11,10,12,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145127 : Forces 14 118 14 [1,3,0,11,10,12,6,9,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145128 : Forces 14 118 14 [1,3,0,11,10,12,6,9,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105276 : Forces 14 118 13 [1,3,0,11,10,12,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step145125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145127⟩, step145128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105277 : Forces 14 118 13 [1,3,0,11,10,0,6,9,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105278 : Forces 14 118 13 [1,3,0,11,10,0,6,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60962 : Forces 14 118 12 [1,3,0,11,10,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105275⟩, True.intro⟩, True.intro⟩, step105276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105277⟩, step105278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60963 : Forces 14 118 12 [1,3,0,0,10,11,6,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step105279 : Forces 14 118 13 [1,3,0,0,10,0,6,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105280 : Forces 14 118 13 [1,3,12,0,10,0,6,9,8,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105281 : Forces 14 118 13 [1,3,0,12,10,0,6,9,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105282 : Forces 14 118 13 [1,3,0,0,10,12,6,9,8,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step105283 : Forces 14 118 13 [1,3,0,0,10,0,6,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60964 : Forces 14 118 12 [1,3,0,0,10,0,6,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step105279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105280⟩, step105281⟩, True.intro⟩, step105282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105284 : Forces 14 118 13 [1,3,0,0,10,0,6,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105285 : Forces 14 118 13 [1,3,12,0,10,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145129 : Forces 14 118 14 [1,3,0,12,10,0,6,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145130 : Forces 14 118 14 [1,3,13,12,10,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145131 : Forces 14 118 14 [1,3,0,12,10,13,6,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step145132 : Forces 14 118 14 [1,3,0,12,10,0,6,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step105286 : Forces 14 118 13 [1,3,0,12,10,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step145129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145130⟩, True.intro⟩, True.intro⟩, step145131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105287 : Forces 14 118 13 [1,3,0,0,10,12,6,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105288 : Forces 14 118 13 [1,3,0,0,10,0,6,9,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step60965 : Forces 14 118 12 [1,3,0,0,10,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step105284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105285⟩, step105286⟩, True.intro⟩, step105287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32438 : Forces 14 118 11 [1,3,0,0,10,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60961⟩, step60962⟩, True.intro⟩, step60963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60964⟩, step60965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60966 : Forces 14 118 12 [1,3,0,0,0,10,6,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60967 : Forces 14 118 12 [1,3,11,0,0,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105289 : Forces 14 118 13 [1,3,0,11,0,10,6,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105290 : Forces 14 118 13 [1,3,12,11,0,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step105291 : Forces 14 118 13 [1,3,0,11,12,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step145133 : Forces 14 118 14 [1,3,0,11,0,10,6,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145134 : Forces 14 118 14 [1,3,13,11,0,10,6,9,8,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145135 : Forces 14 118 14 [1,3,0,11,13,10,6,9,8,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145136 : Forces 14 118 14 [1,3,0,11,0,10,6,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105292 : Forces 14 118 13 [1,3,0,11,0,10,6,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step145133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145134⟩, True.intro⟩, step145135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105293 : Forces 14 118 13 [1,3,0,11,0,10,6,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60968 : Forces 14 118 12 [1,3,0,11,0,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105290⟩, True.intro⟩, step105291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105292⟩, step105293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105294 : Forces 14 118 13 [1,3,0,0,11,10,6,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step105295 : Forces 14 118 13 [1,3,12,0,11,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105296 : Forces 14 118 13 [1,3,0,12,11,10,6,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step105297 : Forces 14 118 13 [1,3,0,0,11,10,6,9,8,12,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step105298 : Forces 14 118 13 [1,3,0,0,11,10,6,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60969 : Forces 14 118 12 [1,3,0,0,11,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step105294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105295⟩, step105296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105297⟩, step105298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60970 : Forces 14 118 12 [1,3,0,0,0,10,6,9,8,11,0,5,2] [] Required := by
  refine priced 9997 [(370,p 0x6cd5a86ad24cf2c518828c2),(741,p 0x6cd5a85ad244d24418820c2),(370,p 0x365ad43cb24418820c2)] ?_
  decide +kernel

theorem step60971 : Forces 14 118 12 [1,3,0,0,0,10,6,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32439 : Forces 14 118 11 [1,3,0,0,0,10,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step60966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60967⟩, step60968⟩, step60969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60970⟩, step60971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60972 : Forces 14 118 12 [1,3,0,0,0,0,6,9,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step60973 : Forces 14 118 12 [1,3,11,0,0,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105299 : Forces 14 118 13 [1,3,0,11,0,0,6,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105300 : Forces 14 118 13 [1,3,12,11,0,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step105301 : Forces 14 118 13 [1,3,0,11,12,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step105302 : Forces 14 118 13 [1,3,0,11,0,12,6,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105303 : Forces 14 118 13 [1,3,0,11,0,0,6,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60974 : Forces 14 118 12 [1,3,0,11,0,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105300⟩, True.intro⟩, step105301⟩, step105302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105304 : Forces 14 118 13 [1,3,0,0,11,0,6,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105305 : Forces 14 118 13 [1,3,12,0,11,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105306 : Forces 14 118 13 [1,3,0,12,11,0,6,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step105307 : Forces 14 118 13 [1,3,0,0,11,12,6,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105308 : Forces 14 118 13 [1,3,0,0,11,0,6,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60975 : Forces 14 118 12 [1,3,0,0,11,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step105304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105305⟩, step105306⟩, True.intro⟩, step105307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60976 : Forces 14 118 12 [1,3,0,0,0,11,6,9,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step60977 : Forces 14 118 12 [1,3,0,0,0,0,6,9,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32440 : Forces 14 118 11 [1,3,0,0,0,0,6,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step60972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60973⟩, step60974⟩, step60975⟩, step60976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32441 : Forces 14 118 11 [1,3,0,0,0,0,6,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17461 : Forces 14 118 10 [1,3,0,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32436⟩, step32437⟩, step32438⟩, step32439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32440⟩, step32441⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
