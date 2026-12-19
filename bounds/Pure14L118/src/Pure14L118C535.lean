import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33163 : Forces 14 118 11 [1,3,0,0,0,8,0,0,9,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step33164 : Forces 14 118 11 [1,3,10,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step63396 : Forces 14 118 12 [1,3,0,10,0,8,0,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step63397 : Forces 14 118 12 [1,3,11,10,0,8,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63398 : Forces 14 118 12 [1,3,0,10,11,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110187 : Forces 14 118 13 [1,3,0,10,0,8,11,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110188 : Forces 14 118 13 [1,3,12,10,0,8,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step149001 : Forces 14 118 14 [1,3,0,10,12,8,11,0,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step149002 : Forces 14 118 14 [1,3,13,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149003 : Forces 14 118 14 [1,3,0,10,12,8,11,13,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step149004 : Forces 14 118 14 [1,3,0,10,12,8,11,0,9,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110189 : Forces 14 118 13 [1,3,0,10,12,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149003⟩, True.intro⟩, True.intro⟩, step149004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149005 : Forces 14 118 14 [1,3,0,10,0,8,11,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149006 : Forces 14 118 14 [1,3,13,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step149007 : Forces 14 118 14 [1,3,0,10,13,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149008 : Forces 14 118 14 [1,3,0,10,0,8,11,12,9,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110190 : Forces 14 118 13 [1,3,0,10,0,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149006⟩, True.intro⟩, step149007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110191 : Forces 14 118 13 [1,3,0,10,0,8,11,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63399 : Forces 14 118 12 [1,3,0,10,0,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110188⟩, True.intro⟩, step110189⟩, True.intro⟩, True.intro⟩, step110190⟩, True.intro⟩, True.intro⟩, step110191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110192 : Forces 14 118 13 [1,3,0,10,0,8,0,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110193 : Forces 14 118 13 [1,3,12,10,0,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110194 : Forces 14 118 13 [1,3,0,10,12,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110195 : Forces 14 118 13 [1,3,0,10,0,8,12,11,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110196 : Forces 14 118 13 [1,3,0,10,0,8,0,11,9,6,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63400 : Forces 14 118 12 [1,3,0,10,0,8,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110193⟩, True.intro⟩, step110194⟩, True.intro⟩, step110195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63401 : Forces 14 118 12 [1,3,0,10,0,8,0,0,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33165 : Forces 14 118 11 [1,3,0,10,0,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63397⟩, True.intro⟩, step63398⟩, True.intro⟩, step63399⟩, step63400⟩, True.intro⟩, True.intro⟩, step63401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63402 : Forces 14 118 12 [1,3,0,0,10,8,0,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step63403 : Forces 14 118 12 [1,3,11,0,10,8,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step63404 : Forces 14 118 12 [1,3,0,11,10,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110197 : Forces 14 118 13 [1,3,0,0,10,8,11,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110198 : Forces 14 118 13 [1,3,12,0,10,8,11,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step149009 : Forces 14 118 14 [1,3,0,12,10,8,11,0,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step149010 : Forces 14 118 14 [1,3,13,12,10,8,11,0,9,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step149011 : Forces 14 118 14 [1,3,0,12,10,8,11,13,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step149012 : Forces 14 118 14 [1,3,0,12,10,8,11,0,9,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step110199 : Forces 14 118 13 [1,3,0,12,10,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149011⟩, True.intro⟩, True.intro⟩, step149012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149013 : Forces 14 118 14 [1,3,0,0,10,8,11,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step167503 : Forces 14 118 15 [1,3,13,0,10,8,11,12,9,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167504 : Forces 14 118 15 [1,3,13,14,10,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step167505 : Forces 14 118 15 [1,3,13,0,10,8,11,12,9,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149014 : Forces 14 118 14 [1,3,13,0,10,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step167503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149015 : Forces 14 118 14 [1,3,0,13,10,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step149016 : Forces 14 118 14 [1,3,0,0,10,8,11,12,9,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step110200 : Forces 14 118 13 [1,3,0,0,10,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149014⟩, step149015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110201 : Forces 14 118 13 [1,3,0,0,10,8,11,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63405 : Forces 14 118 12 [1,3,0,0,10,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110198⟩, step110199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110200⟩, True.intro⟩, True.intro⟩, step110201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110202 : Forces 14 118 13 [1,3,0,0,10,8,0,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step110203 : Forces 14 118 13 [1,3,12,0,10,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110204 : Forces 14 118 13 [1,3,0,12,10,8,0,11,9,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110205 : Forces 14 118 13 [1,3,0,0,10,8,12,11,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step110206 : Forces 14 118 13 [1,3,0,0,10,8,0,11,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step63406 : Forces 14 118 12 [1,3,0,0,10,8,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110203⟩, step110204⟩, True.intro⟩, True.intro⟩, step110205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63407 : Forces 14 118 12 [1,3,0,0,10,8,0,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step33166 : Forces 14 118 11 [1,3,0,0,10,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63403⟩, step63404⟩, True.intro⟩, True.intro⟩, step63405⟩, step63406⟩, True.intro⟩, True.intro⟩, step63407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63408 : Forces 14 118 12 [1,3,0,0,0,8,10,0,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step63409 : Forces 14 118 12 [1,3,11,0,0,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step110207 : Forces 14 118 13 [1,3,0,11,0,8,10,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step110208 : Forces 14 118 13 [1,3,12,11,0,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step149017 : Forces 14 118 14 [1,3,0,11,12,8,10,0,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step149018 : Forces 14 118 14 [1,3,13,11,12,8,10,0,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149019 : Forces 14 118 14 [1,3,0,11,12,8,10,13,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step149020 : Forces 14 118 14 [1,3,0,11,12,8,10,0,9,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110209 : Forces 14 118 13 [1,3,0,11,12,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149019⟩, True.intro⟩, True.intro⟩, step149020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149021 : Forces 14 118 14 [1,3,0,11,0,8,10,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149022 : Forces 14 118 14 [1,3,13,11,0,8,10,12,9,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step149023 : Forces 14 118 14 [1,3,0,11,13,8,10,12,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149024 : Forces 14 118 14 [1,3,0,11,0,8,10,12,9,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110210 : Forces 14 118 13 [1,3,0,11,0,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149022⟩, True.intro⟩, step149023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110211 : Forces 14 118 13 [1,3,0,11,0,8,10,0,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63410 : Forces 14 118 12 [1,3,0,11,0,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110208⟩, True.intro⟩, step110209⟩, True.intro⟩, True.intro⟩, step110210⟩, True.intro⟩, True.intro⟩, step110211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110212 : Forces 14 118 13 [1,3,0,0,11,8,10,0,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110213 : Forces 14 118 13 [1,3,12,0,11,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step149025 : Forces 14 118 14 [1,3,0,12,11,8,10,0,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step149026 : Forces 14 118 14 [1,3,13,12,11,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step149027 : Forces 14 118 14 [1,3,0,12,11,8,10,13,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step149028 : Forces 14 118 14 [1,3,0,12,11,8,10,0,9,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110214 : Forces 14 118 13 [1,3,0,12,11,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149027⟩, True.intro⟩, True.intro⟩, step149028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149029 : Forces 14 118 14 [1,3,0,0,11,8,10,12,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step167506 : Forces 14 118 15 [1,3,13,0,11,8,10,12,9,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167507 : Forces 14 118 15 [1,3,13,14,11,8,10,12,9,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step167508 : Forces 14 118 15 [1,3,13,0,11,8,10,12,9,6,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step149030 : Forces 14 118 14 [1,3,13,0,11,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step167506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149031 : Forces 14 118 14 [1,3,0,13,11,8,10,12,9,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149032 : Forces 14 118 14 [1,3,0,0,11,8,10,12,9,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110215 : Forces 14 118 13 [1,3,0,0,11,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149030⟩, step149031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110216 : Forces 14 118 13 [1,3,0,0,11,8,10,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63411 : Forces 14 118 12 [1,3,0,0,11,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110213⟩, step110214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110215⟩, True.intro⟩, True.intro⟩, step110216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110217 : Forces 14 118 13 [1,3,0,0,0,8,10,11,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step110218 : Forces 14 118 13 [1,3,12,0,0,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step149033 : Forces 14 118 14 [1,3,0,12,0,8,10,11,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step149034 : Forces 14 118 14 [1,3,13,12,0,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step149035 : Forces 14 118 14 [1,3,0,12,13,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step149036 : Forces 14 118 14 [1,3,0,12,0,8,10,11,9,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110219 : Forces 14 118 13 [1,3,0,12,0,8,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149034⟩, True.intro⟩, step149035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110220 : Forces 14 118 13 [1,3,0,0,12,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110221 : Forces 14 118 13 [1,3,0,0,0,8,10,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step63412 : Forces 14 118 12 [1,3,0,0,0,8,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110218⟩, step110219⟩, step110220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63413 : Forces 14 118 12 [1,3,0,0,0,8,10,0,9,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33167 : Forces 14 118 11 [1,3,0,0,0,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63409⟩, step63410⟩, step63411⟩, True.intro⟩, True.intro⟩, step63412⟩, True.intro⟩, True.intro⟩, step63413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63414 : Forces 14 118 12 [1,3,0,0,0,8,0,10,9,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step63415 : Forces 14 118 12 [1,3,11,0,0,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step110222 : Forces 14 118 13 [1,3,0,11,0,8,0,10,9,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step110223 : Forces 14 118 13 [1,3,12,11,0,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step110224 : Forces 14 118 13 [1,3,0,11,12,8,0,10,9,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step149037 : Forces 14 118 14 [1,3,0,11,0,8,12,10,9,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step167509 : Forces 14 118 15 [1,3,13,11,0,8,12,10,9,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step167510 : Forces 14 118 15 [1,3,13,11,14,8,12,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step167511 : Forces 14 118 15 [1,3,13,11,0,8,12,10,9,6,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step149038 : Forces 14 118 14 [1,3,13,11,0,8,12,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step167509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149039 : Forces 14 118 14 [1,3,0,11,13,8,12,10,9,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step149040 : Forces 14 118 14 [1,3,0,11,0,8,12,10,9,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110225 : Forces 14 118 13 [1,3,0,11,0,8,12,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step149037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149038⟩, True.intro⟩, step149039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110226 : Forces 14 118 13 [1,3,0,11,0,8,0,10,9,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63416 : Forces 14 118 12 [1,3,0,11,0,8,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step110222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110223⟩, True.intro⟩, step110224⟩, True.intro⟩, step110225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63417 : Forces 14 118 12 [1,3,0,0,11,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63418 : Forces 14 118 12 [1,3,0,0,0,8,11,10,9,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step63419 : Forces 14 118 12 [1,3,0,0,0,8,0,10,9,6,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step33168 : Forces 14 118 11 [1,3,0,0,0,8,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step63414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63415⟩, step63416⟩, step63417⟩, True.intro⟩, step63418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33169 : Forces 14 118 11 [1,3,0,0,0,8,0,0,9,6,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17614 : Forces 14 118 10 [1,3,0,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step33163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33164⟩, step33165⟩, step33166⟩, True.intro⟩, step33167⟩, step33168⟩, True.intro⟩, True.intro⟩, step33169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17615 : Forces 14 118 10 [1,3,0,0,0,8,0,0,0,6,9,5,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step17616 : Forces 14 118 10 [1,3,0,0,0,0,8,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step33170 : Forces 14 118 11 [1,3,9,0,0,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step33171 : Forces 14 118 11 [1,3,9,10,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step63420 : Forces 14 118 12 [1,3,9,0,10,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step63421 : Forces 14 118 12 [1,3,9,11,10,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step167512 : Forces 14 118 15 [1,3,9,0,10,11,8,0,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step167513 : Forces 14 118 15 [1,3,9,14,10,11,8,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c)] ?_
  decide +kernel

theorem step177278 : Forces 14 118 16 [1,3,9,0,10,11,8,14,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177279 : Forces 14 118 16 [1,3,9,15,10,11,8,14,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad45ca4a04a4e),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177280 : Forces 14 118 16 [1,3,9,0,10,11,8,14,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177281 : Forces 14 118 16 [1,3,9,0,10,11,8,14,0,6,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167514 : Forces 14 118 15 [1,3,9,0,10,11,8,14,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177280⟩, True.intro⟩, step177281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177282 : Forces 14 118 16 [1,3,9,0,10,11,8,0,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177283 : Forces 14 118 16 [1,3,9,15,10,11,8,0,14,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a26420e)] ?_
  decide +kernel

theorem step177284 : Forces 14 118 16 [1,3,9,0,10,11,8,15,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177285 : Forces 14 118 16 [1,3,9,0,10,11,8,0,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167515 : Forces 14 118 15 [1,3,9,0,10,11,8,0,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177284⟩, True.intro⟩, True.intro⟩, step177285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167516 : Forces 14 118 15 [1,3,9,0,10,11,8,0,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149041 : Forces 14 118 14 [1,3,9,0,10,11,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167514⟩, step167515⟩, True.intro⟩, step167516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110227 : Forces 14 118 13 [1,3,9,0,10,11,8,0,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149041
  decide +kernel

theorem step63422 : Forces 14 118 12 [1,3,9,0,10,11,8,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110227
  decide +kernel

theorem step167517 : Forces 14 118 15 [1,3,9,0,10,0,8,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step167518 : Forces 14 118 15 [1,3,9,14,10,0,8,11,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177286 : Forces 14 118 16 [1,3,9,0,10,14,8,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177287 : Forces 14 118 16 [1,3,9,15,10,14,8,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step177288 : Forces 14 118 16 [1,3,9,0,10,14,8,11,15,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step177289 : Forces 14 118 16 [1,3,9,0,10,14,8,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step167519 : Forces 14 118 15 [1,3,9,0,10,14,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177288⟩, True.intro⟩, step177289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167520 : Forces 14 118 15 [1,3,9,0,10,0,8,11,14,6,0,5,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a85ad244731458a41852082902),(715,p 0x6cd5a85ad244731458a41842082102)] ?_
  decide +kernel

theorem step167521 : Forces 14 118 15 [1,3,9,0,10,0,8,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step149042 : Forces 14 118 14 [1,3,9,0,10,0,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167518⟩, True.intro⟩, step167519⟩, True.intro⟩, True.intro⟩, step167520⟩, True.intro⟩, step167521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110228 : Forces 14 118 13 [1,3,9,0,10,0,8,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149042
  decide +kernel

theorem step63423 : Forces 14 118 12 [1,3,9,0,10,0,8,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110228
  decide +kernel

theorem step63424 : Forces 14 118 12 [1,3,9,0,10,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step63425 : Forces 14 118 12 [1,3,9,0,10,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step33172 : Forces 14 118 11 [1,3,9,0,10,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63421⟩, True.intro⟩, step63422⟩, True.intro⟩, step63423⟩, step63424⟩, True.intro⟩, step63425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63426 : Forces 14 118 12 [1,3,9,0,0,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step63427 : Forces 14 118 12 [1,3,9,11,0,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad455321071a2948),(5000,p 0x4c8420294a)] ?_
  decide +kernel

theorem step167522 : Forces 14 118 15 [1,3,9,0,11,10,8,0,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step167523 : Forces 14 118 15 [1,3,9,14,11,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51554941c420c)] ?_
  decide +kernel

theorem step177290 : Forces 14 118 16 [1,3,9,0,11,10,8,14,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177291 : Forces 14 118 16 [1,3,9,15,11,10,8,14,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a50)] ?_
  decide +kernel

theorem step177292 : Forces 14 118 16 [1,3,9,0,11,10,8,14,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177293 : Forces 14 118 16 [1,3,9,0,11,10,8,14,0,6,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167524 : Forces 14 118 15 [1,3,9,0,11,10,8,14,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177292⟩, True.intro⟩, step177293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177294 : Forces 14 118 16 [1,3,9,0,11,10,8,0,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177295 : Forces 14 118 16 [1,3,9,15,11,10,8,0,14,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a26420e)] ?_
  decide +kernel

theorem step177296 : Forces 14 118 16 [1,3,9,0,11,10,8,15,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step177297 : Forces 14 118 16 [1,3,9,0,11,10,8,0,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step167525 : Forces 14 118 15 [1,3,9,0,11,10,8,0,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step177294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177296⟩, True.intro⟩, True.intro⟩, step177297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167526 : Forces 14 118 15 [1,3,9,0,11,10,8,0,0,6,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step149043 : Forces 14 118 14 [1,3,9,0,11,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step167522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167524⟩, step167525⟩, True.intro⟩, step167526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110229 : Forces 14 118 13 [1,3,9,0,11,10,8,0,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step149043
  decide +kernel

theorem step63428 : Forces 14 118 12 [1,3,9,0,11,10,8,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step110229
  decide +kernel

theorem step63429 : Forces 14 118 12 [1,3,9,0,0,10,8,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step63430 : Forces 14 118 12 [1,3,9,0,0,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step63431 : Forces 14 118 12 [1,3,9,0,0,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33173 : Forces 14 118 11 [1,3,9,0,0,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63427⟩, step63428⟩, True.intro⟩, True.intro⟩, step63429⟩, step63430⟩, True.intro⟩, step63431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33174 : Forces 14 118 11 [1,3,9,0,0,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58841842082102),(1666,p 0x94a46962108)] ?_
  decide +kernel

theorem step33175 : Forces 14 118 11 [1,3,9,0,0,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884206962108)] ?_
  decide +kernel

theorem step33176 : Forces 14 118 11 [1,3,9,0,0,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1754941c79e58841842082102),(741,p 0x1754941c79a58841842082102),(370,p 0x1544841c79a58841842082102),(2593,p 0x4c84207962108)] ?_
  decide +kernel

theorem step17617 : Forces 14 118 10 [1,3,9,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33171⟩, step33172⟩, step33173⟩, True.intro⟩, step33174⟩, step33175⟩, True.intro⟩, step33176⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
