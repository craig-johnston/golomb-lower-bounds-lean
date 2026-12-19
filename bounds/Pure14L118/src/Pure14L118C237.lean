import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28278 : Forces 14 118 11 [1,3,0,0,0,5,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28279 : Forces 14 118 11 [1,3,10,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step52179 : Forces 14 118 12 [1,3,0,10,0,5,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52180 : Forces 14 118 12 [1,3,11,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91191 : Forces 14 118 13 [1,3,0,10,11,5,9,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step91192 : Forces 14 118 13 [1,3,12,10,11,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step91193 : Forces 14 118 13 [1,3,0,10,11,5,9,12,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91194 : Forces 14 118 13 [1,3,0,10,11,5,9,0,7,12,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step135133 : Forces 14 118 14 [1,3,0,10,11,5,9,0,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135134 : Forces 14 118 14 [1,3,13,10,11,5,9,0,7,0,12,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step135135 : Forces 14 118 14 [1,3,0,10,11,5,9,13,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step135136 : Forces 14 118 14 [1,3,0,10,11,5,9,0,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step91195 : Forces 14 118 13 [1,3,0,10,11,5,9,0,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step135133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135135⟩, True.intro⟩, step135136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52181 : Forces 14 118 12 [1,3,0,10,11,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91193⟩, True.intro⟩, step91194⟩, step91195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91196 : Forces 14 118 13 [1,3,0,10,0,5,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91197 : Forces 14 118 13 [1,3,12,10,0,5,9,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step91198 : Forces 14 118 13 [1,3,0,10,12,5,9,11,7,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step135137 : Forces 14 118 14 [1,3,0,10,0,5,9,11,7,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135138 : Forces 14 118 14 [1,3,13,10,0,5,9,11,7,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step135139 : Forces 14 118 14 [1,3,0,10,13,5,9,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step135140 : Forces 14 118 14 [1,3,0,10,0,5,9,11,7,12,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step91199 : Forces 14 118 13 [1,3,0,10,0,5,9,11,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step135137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135138⟩, True.intro⟩, step135139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91200 : Forces 14 118 13 [1,3,0,10,0,5,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step52182 : Forces 14 118 12 [1,3,0,10,0,5,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91197⟩, True.intro⟩, step91198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91199⟩, step91200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91201 : Forces 14 118 13 [1,3,0,10,0,5,9,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135141 : Forces 14 118 14 [1,3,12,10,0,5,9,0,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step135142 : Forces 14 118 14 [1,3,12,10,13,5,9,0,7,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135143 : Forces 14 118 14 [1,3,12,10,0,5,9,13,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step135144 : Forces 14 118 14 [1,3,12,10,0,5,9,0,7,11,13,6,2] [] Required := by
  refine priced 7 [(1,p 0x54941c4a0c3c72902946)] ?_
  decide +kernel

theorem step91202 : Forces 14 118 13 [1,3,12,10,0,5,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step135141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135142⟩, True.intro⟩, True.intro⟩, step135143⟩, True.intro⟩, True.intro⟩, step135144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91203 : Forces 14 118 13 [1,3,0,10,12,5,9,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step135145 : Forces 14 118 14 [1,3,0,10,0,5,9,12,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135146 : Forces 14 118 14 [1,3,13,10,0,5,9,12,7,11,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step135147 : Forces 14 118 14 [1,3,0,10,13,5,9,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135148 : Forces 14 118 14 [1,3,0,10,0,5,9,12,7,11,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91204 : Forces 14 118 13 [1,3,0,10,0,5,9,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step135145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135146⟩, True.intro⟩, step135147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91205 : Forces 14 118 13 [1,3,0,10,0,5,9,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52183 : Forces 14 118 12 [1,3,0,10,0,5,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91202⟩, True.intro⟩, step91203⟩, True.intro⟩, True.intro⟩, step91204⟩, True.intro⟩, True.intro⟩, step91205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91206 : Forces 14 118 13 [1,3,0,10,0,5,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91207 : Forces 14 118 13 [1,3,12,10,0,5,9,0,7,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step91208 : Forces 14 118 13 [1,3,0,10,12,5,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step91209 : Forces 14 118 13 [1,3,0,10,0,5,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91210 : Forces 14 118 13 [1,3,0,10,0,5,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52184 : Forces 14 118 12 [1,3,0,10,0,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91207⟩, True.intro⟩, step91208⟩, True.intro⟩, True.intro⟩, step91209⟩, True.intro⟩, step91210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28280 : Forces 14 118 11 [1,3,0,10,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52180⟩, True.intro⟩, step52181⟩, True.intro⟩, True.intro⟩, step52182⟩, True.intro⟩, step52183⟩, step52184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52185 : Forces 14 118 12 [1,3,0,0,10,5,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step52186 : Forces 14 118 12 [1,3,11,0,10,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91211 : Forces 14 118 13 [1,3,0,11,10,5,9,0,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step91212 : Forces 14 118 13 [1,3,12,11,10,5,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91213 : Forces 14 118 13 [1,3,0,11,10,5,9,12,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step91214 : Forces 14 118 13 [1,3,0,11,10,5,9,0,7,12,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step135149 : Forces 14 118 14 [1,3,0,11,10,5,9,0,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135150 : Forces 14 118 14 [1,3,13,11,10,5,9,0,7,0,12,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step135151 : Forces 14 118 14 [1,3,0,11,10,5,9,13,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step135152 : Forces 14 118 14 [1,3,0,11,10,5,9,0,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step91215 : Forces 14 118 13 [1,3,0,11,10,5,9,0,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step135149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135151⟩, True.intro⟩, step135152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52187 : Forces 14 118 12 [1,3,0,11,10,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91213⟩, True.intro⟩, step91214⟩, step91215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52188 : Forces 14 118 12 [1,3,0,0,10,5,9,11,7,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step91216 : Forces 14 118 13 [1,3,0,0,10,5,9,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91217 : Forces 14 118 13 [1,3,12,0,10,5,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91218 : Forces 14 118 13 [1,3,0,12,10,5,9,0,7,11,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a4b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step91219 : Forces 14 118 13 [1,3,0,0,10,5,9,12,7,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step91220 : Forces 14 118 13 [1,3,0,0,10,5,9,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52189 : Forces 14 118 12 [1,3,0,0,10,5,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91217⟩, step91218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91219⟩, True.intro⟩, True.intro⟩, step91220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91221 : Forces 14 118 13 [1,3,0,0,10,5,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step91222 : Forces 14 118 13 [1,3,12,0,10,5,9,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step135153 : Forces 14 118 14 [1,3,0,12,10,5,9,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135154 : Forces 14 118 14 [1,3,13,12,10,5,9,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135155 : Forces 14 118 14 [1,3,0,12,10,5,9,13,7,0,11,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step135156 : Forces 14 118 14 [1,3,0,12,10,5,9,0,7,13,11,6,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step91223 : Forces 14 118 13 [1,3,0,12,10,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step135153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135155⟩, True.intro⟩, step135156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91224 : Forces 14 118 13 [1,3,0,0,10,5,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91225 : Forces 14 118 13 [1,3,0,0,10,5,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52190 : Forces 14 118 12 [1,3,0,0,10,5,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91222⟩, step91223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91224⟩, True.intro⟩, step91225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28281 : Forces 14 118 11 [1,3,0,0,10,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52186⟩, step52187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52188⟩, True.intro⟩, step52189⟩, step52190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52191 : Forces 14 118 12 [1,3,0,0,0,5,9,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step52192 : Forces 14 118 12 [1,3,11,0,0,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91226 : Forces 14 118 13 [1,3,0,11,0,5,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91227 : Forces 14 118 13 [1,3,12,11,0,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step91228 : Forces 14 118 13 [1,3,0,11,12,5,9,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91229 : Forces 14 118 13 [1,3,0,11,0,5,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step135157 : Forces 14 118 14 [1,3,0,11,0,5,9,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135158 : Forces 14 118 14 [1,3,13,11,0,5,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135159 : Forces 14 118 14 [1,3,0,11,13,5,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step135160 : Forces 14 118 14 [1,3,0,11,0,5,9,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step91230 : Forces 14 118 13 [1,3,0,11,0,5,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step135157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135158⟩, True.intro⟩, step135159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52193 : Forces 14 118 12 [1,3,0,11,0,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91227⟩, True.intro⟩, step91228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91229⟩, step91230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52194 : Forces 14 118 12 [1,3,0,0,11,5,9,10,7,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step52195 : Forces 14 118 12 [1,3,0,0,0,5,9,10,7,11,0,6,2] [] Required := by
  refine priced 9999 [(222,p 0xd9ab50d5a46ad055134618830c2),(445,p 0x6cd5a85ad244d24418820c2),(666,p 0x366ad43cd24418820c2),(223,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step52196 : Forces 14 118 12 [1,3,0,0,0,5,9,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28282 : Forces 14 118 11 [1,3,0,0,0,5,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52192⟩, step52193⟩, step52194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52195⟩, step52196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52197 : Forces 14 118 12 [1,3,0,0,0,5,9,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step52198 : Forces 14 118 12 [1,3,11,0,0,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91231 : Forces 14 118 13 [1,3,0,11,0,5,9,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135161 : Forces 14 118 14 [1,3,12,11,0,5,9,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step135162 : Forces 14 118 14 [1,3,12,11,13,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step135163 : Forces 14 118 14 [1,3,12,11,0,5,9,13,7,10,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step135164 : Forces 14 118 14 [1,3,12,11,0,5,9,0,7,10,13,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step91232 : Forces 14 118 13 [1,3,12,11,0,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step135161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135162⟩, True.intro⟩, True.intro⟩, step135163⟩, True.intro⟩, True.intro⟩, step135164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91233 : Forces 14 118 13 [1,3,0,11,12,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91234 : Forces 14 118 13 [1,3,0,11,0,5,9,12,7,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad22d6826394834618830c2),(833,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step91235 : Forces 14 118 13 [1,3,0,11,0,5,9,0,7,10,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52199 : Forces 14 118 12 [1,3,0,11,0,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91232⟩, True.intro⟩, step91233⟩, True.intro⟩, True.intro⟩, step91234⟩, True.intro⟩, True.intro⟩, step91235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91236 : Forces 14 118 13 [1,3,0,0,11,5,9,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91237 : Forces 14 118 13 [1,3,12,0,11,5,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91238 : Forces 14 118 13 [1,3,0,12,11,5,9,0,7,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4b94838a4184a0a34618830c2),(527,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step91239 : Forces 14 118 13 [1,3,0,0,11,5,9,12,7,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step91240 : Forces 14 118 13 [1,3,0,0,11,5,9,0,7,10,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x15250712830f2c418820c2),(689,p 0x15250712830d24418820c2),(345,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step52200 : Forces 14 118 12 [1,3,0,0,11,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91237⟩, step91238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91239⟩, True.intro⟩, True.intro⟩, step91240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52201 : Forces 14 118 12 [1,3,0,0,0,5,9,11,7,10,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step52202 : Forces 14 118 12 [1,3,0,0,0,5,9,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28283 : Forces 14 118 11 [1,3,0,0,0,5,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step52197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52198⟩, step52199⟩, step52200⟩, True.intro⟩, True.intro⟩, step52201⟩, True.intro⟩, True.intro⟩, step52202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52203 : Forces 14 118 12 [1,3,0,0,0,5,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step52204 : Forces 14 118 12 [1,3,11,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step91241 : Forces 14 118 13 [1,3,0,11,0,5,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91242 : Forces 14 118 13 [1,3,12,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135165 : Forces 14 118 14 [1,3,0,11,12,5,9,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135166 : Forces 14 118 14 [1,3,13,11,12,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step174192 : Forces 14 118 16 [1,3,0,11,12,5,9,13,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174193 : Forces 14 118 16 [1,3,15,11,12,5,9,13,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174194 : Forces 14 118 16 [1,3,0,11,12,5,9,13,7,15,10,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step161922 : Forces 14 118 15 [1,3,0,11,12,5,9,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135167 : Forces 14 118 14 [1,3,0,11,12,5,9,13,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step161922
  decide +kernel

theorem step135168 : Forces 14 118 14 [1,3,0,11,12,5,9,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step91243 : Forces 14 118 13 [1,3,0,11,12,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step135165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135167⟩, True.intro⟩, step135168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135169 : Forces 14 118 14 [1,3,0,11,0,5,9,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135170 : Forces 14 118 14 [1,3,13,11,0,5,9,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135171 : Forces 14 118 14 [1,3,0,11,13,5,9,12,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step135172 : Forces 14 118 14 [1,3,0,11,0,5,9,12,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step91244 : Forces 14 118 13 [1,3,0,11,0,5,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step135169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135170⟩, True.intro⟩, step135171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91245 : Forces 14 118 13 [1,3,0,11,0,5,9,0,7,12,10,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52205 : Forces 14 118 12 [1,3,0,11,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step91241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91242⟩, True.intro⟩, step91243⟩, True.intro⟩, True.intro⟩, step91244⟩, True.intro⟩, step91245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52206 : Forces 14 118 12 [1,3,0,0,11,5,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step52207 : Forces 14 118 12 [1,3,0,0,0,5,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step52208 : Forces 14 118 12 [1,3,0,0,0,5,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28284 : Forces 14 118 11 [1,3,0,0,0,5,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step52203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52204⟩, step52205⟩, step52206⟩, True.intro⟩, True.intro⟩, step52207⟩, True.intro⟩, step52208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14948 : Forces 14 118 10 [1,3,0,0,0,5,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28279⟩, step28280⟩, step28281⟩, True.intro⟩, True.intro⟩, step28282⟩, True.intro⟩, step28283⟩, step28284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28285 : Forces 14 118 11 [1,3,0,0,0,5,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step52209 : Forces 14 118 12 [1,3,10,0,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step91246 : Forces 14 118 13 [1,3,10,11,0,5,0,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step91247 : Forces 14 118 13 [1,3,10,11,12,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step91248 : Forces 14 118 13 [1,3,10,11,0,5,12,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91249 : Forces 14 118 13 [1,3,10,11,0,5,0,9,7,12,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(909,p 0xd96b51120e61a2948),(454,p 0xd96b5111ce61a2948)] ?_
  decide +kernel

theorem step91250 : Forces 14 118 13 [1,3,10,11,0,5,0,9,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c7398314a)] ?_
  decide +kernel

theorem step52210 : Forces 14 118 12 [1,3,10,11,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91247⟩, True.intro⟩, step91248⟩, True.intro⟩, True.intro⟩, step91249⟩, step91250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52211 : Forces 14 118 12 [1,3,10,0,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52212 : Forces 14 118 12 [1,3,10,0,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step91251 : Forces 14 118 13 [1,3,10,0,0,5,0,9,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step174195 : Forces 14 118 16 [1,3,10,12,0,5,0,9,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step174196 : Forces 14 118 16 [1,3,10,12,15,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step174197 : Forces 14 118 16 [1,3,10,12,0,5,15,9,7,11,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x366ad4356918b4111ca40c51862883142),(1053,p 0x1b2d6a1a2948)] ?_
  decide +kernel

theorem step174198 : Forces 14 118 16 [1,3,10,12,0,5,0,9,7,11,15,6,2] [] Required := by
  refine collision 0 4 9 11 26 ?_
  decide +kernel

theorem step161923 : Forces 14 118 15 [1,3,10,12,0,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step174195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174196⟩, True.intro⟩, step174197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135173 : Forces 14 118 14 [1,3,10,12,0,5,0,9,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161923
  decide +kernel

theorem step91252 : Forces 14 118 13 [1,3,10,12,0,5,0,9,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135173
  decide +kernel

theorem step91253 : Forces 14 118 13 [1,3,10,0,12,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91254 : Forces 14 118 13 [1,3,10,0,0,5,12,9,7,11,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step91255 : Forces 14 118 13 [1,3,10,0,0,5,0,9,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52213 : Forces 14 118 12 [1,3,10,0,0,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91252⟩, step91253⟩, True.intro⟩, step91254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52214 : Forces 14 118 12 [1,3,10,0,0,5,0,9,7,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step28286 : Forces 14 118 11 [1,3,10,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52210⟩, step52211⟩, True.intro⟩, step52212⟩, True.intro⟩, True.intro⟩, step52213⟩, step52214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52215 : Forces 14 118 12 [1,3,0,10,0,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91256 : Forces 14 118 13 [1,3,11,10,0,5,0,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step91257 : Forces 14 118 13 [1,3,11,10,12,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step91258 : Forces 14 118 13 [1,3,11,10,0,5,12,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91259 : Forces 14 118 13 [1,3,11,10,0,5,0,9,7,12,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(263,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(1053,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step91260 : Forces 14 118 13 [1,3,11,10,0,5,0,9,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c7398314a)] ?_
  decide +kernel

theorem step52216 : Forces 14 118 12 [1,3,11,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91257⟩, True.intro⟩, step91258⟩, True.intro⟩, True.intro⟩, step91259⟩, step91260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52217 : Forces 14 118 12 [1,3,0,10,11,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52218 : Forces 14 118 12 [1,3,0,10,0,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step91261 : Forces 14 118 13 [1,3,0,10,0,5,0,9,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91262 : Forces 14 118 13 [1,3,12,10,0,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91263 : Forces 14 118 13 [1,3,0,10,12,5,0,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step91264 : Forces 14 118 13 [1,3,0,10,0,5,12,9,7,11,0,6,2] [] Required := by
  refine priced 10002 [(392,p 0x6cd5a86ad2356826414834618830c2),(588,p 0x366ad42d691e314824418820c2),(295,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step91265 : Forces 14 118 13 [1,3,0,10,0,5,0,9,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52219 : Forces 14 118 12 [1,3,0,10,0,5,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91262⟩, True.intro⟩, step91263⟩, True.intro⟩, step91264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91266 : Forces 14 118 13 [1,3,0,10,0,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91267 : Forces 14 118 13 [1,3,12,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91268 : Forces 14 118 13 [1,3,0,10,12,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step91269 : Forces 14 118 13 [1,3,0,10,0,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91270 : Forces 14 118 13 [1,3,0,10,0,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52220 : Forces 14 118 12 [1,3,0,10,0,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91267⟩, True.intro⟩, step91268⟩, True.intro⟩, step91269⟩, True.intro⟩, True.intro⟩, step91270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28287 : Forces 14 118 11 [1,3,0,10,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52216⟩, True.intro⟩, step52217⟩, True.intro⟩, step52218⟩, True.intro⟩, True.intro⟩, step52219⟩, step52220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52221 : Forces 14 118 12 [1,3,0,0,10,5,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step52222 : Forces 14 118 12 [1,3,11,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step52223 : Forces 14 118 12 [1,3,0,11,10,5,0,9,7,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step52224 : Forces 14 118 12 [1,3,0,0,10,5,11,9,7,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step52225 : Forces 14 118 12 [1,3,0,0,10,5,0,9,7,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step91271 : Forces 14 118 13 [1,3,0,0,10,5,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91272 : Forces 14 118 13 [1,3,12,0,10,5,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91273 : Forces 14 118 13 [1,3,0,12,10,5,0,9,7,0,11,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step91274 : Forces 14 118 13 [1,3,0,0,10,5,12,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step91275 : Forces 14 118 13 [1,3,0,0,10,5,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52226 : Forces 14 118 12 [1,3,0,0,10,5,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91272⟩, step91273⟩, True.intro⟩, True.intro⟩, step91274⟩, True.intro⟩, True.intro⟩, step91275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28288 : Forces 14 118 11 [1,3,0,0,10,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52222⟩, step52223⟩, True.intro⟩, True.intro⟩, step52224⟩, True.intro⟩, True.intro⟩, step52225⟩, step52226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52227 : Forces 14 118 12 [1,3,0,0,0,5,10,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step52228 : Forces 14 118 12 [1,3,11,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step91276 : Forces 14 118 13 [1,3,0,11,0,5,10,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91277 : Forces 14 118 13 [1,3,12,11,0,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91278 : Forces 14 118 13 [1,3,0,11,12,5,10,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(278,p 0x6db35491aa40a51c528c34618830c2),(555,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step91279 : Forces 14 118 13 [1,3,0,11,0,5,10,9,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step135174 : Forces 14 118 14 [1,3,0,11,0,5,10,9,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135175 : Forces 14 118 14 [1,3,13,11,0,5,10,9,7,0,12,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step135176 : Forces 14 118 14 [1,3,0,11,13,5,10,9,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step135177 : Forces 14 118 14 [1,3,0,11,0,5,10,9,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step91280 : Forces 14 118 13 [1,3,0,11,0,5,10,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step135174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135175⟩, True.intro⟩, step135176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52229 : Forces 14 118 12 [1,3,0,11,0,5,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91277⟩, True.intro⟩, step91278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91279⟩, step91280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52230 : Forces 14 118 12 [1,3,0,0,11,5,10,9,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52231 : Forces 14 118 12 [1,3,0,0,0,5,10,9,7,11,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step52232 : Forces 14 118 12 [1,3,0,0,0,5,10,9,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28289 : Forces 14 118 11 [1,3,0,0,0,5,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52228⟩, step52229⟩, step52230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52231⟩, step52232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52233 : Forces 14 118 12 [1,3,0,0,0,5,0,9,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91281 : Forces 14 118 13 [1,3,11,0,0,5,0,9,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91282 : Forces 14 118 13 [1,3,11,12,0,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91283 : Forces 14 118 13 [1,3,11,0,12,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91284 : Forces 14 118 13 [1,3,11,0,0,5,12,9,7,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91285 : Forces 14 118 13 [1,3,11,0,0,5,0,9,7,10,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step52234 : Forces 14 118 12 [1,3,11,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91282⟩, step91283⟩, True.intro⟩, step91284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91286 : Forces 14 118 13 [1,3,0,11,0,5,0,9,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91287 : Forces 14 118 13 [1,3,12,11,0,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91288 : Forces 14 118 13 [1,3,0,11,12,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91289 : Forces 14 118 13 [1,3,0,11,0,5,12,9,7,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91290 : Forces 14 118 13 [1,3,0,11,0,5,0,9,7,10,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step52235 : Forces 14 118 12 [1,3,0,11,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91287⟩, True.intro⟩, step91288⟩, True.intro⟩, step91289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52236 : Forces 14 118 12 [1,3,0,0,11,5,0,9,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52237 : Forces 14 118 12 [1,3,0,0,0,5,11,9,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step52238 : Forces 14 118 12 [1,3,0,0,0,5,0,9,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28290 : Forces 14 118 11 [1,3,0,0,0,5,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step52233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52234⟩, step52235⟩, step52236⟩, True.intro⟩, step52237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28291 : Forces 14 118 11 [1,3,0,0,0,5,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14949 : Forces 14 118 10 [1,3,0,0,0,5,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28286⟩, step28287⟩, step28288⟩, True.intro⟩, step28289⟩, True.intro⟩, True.intro⟩, step28290⟩, step28291⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
