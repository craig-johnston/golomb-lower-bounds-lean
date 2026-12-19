import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31511 : Forces 14 118 11 [1,3,0,6,0,8,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step31512 : Forces 14 118 11 [1,3,10,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(676,p 0x6db35492ea92730f1ca40c51862883142),(135,p 0xdae52924d11ce61a2948),(270,p 0x36a94a493447398314a),(676,p 0x32a94a493447398294a),(135,p 0xc94a513447398294a),(135,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step57822 : Forces 14 118 12 [1,3,0,6,10,8,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step57823 : Forces 14 118 12 [1,3,11,6,10,8,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step99016 : Forces 14 118 13 [1,3,0,6,10,8,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99017 : Forces 14 118 13 [1,3,12,6,10,8,11,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step99018 : Forces 14 118 13 [1,3,0,6,10,8,11,12,9,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step139980 : Forces 14 118 14 [1,3,0,6,10,8,11,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step139981 : Forces 14 118 14 [1,3,13,6,10,8,11,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step139982 : Forces 14 118 14 [1,3,0,6,10,8,11,13,9,12,0,5,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step139983 : Forces 14 118 14 [1,3,0,6,10,8,11,0,9,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step99019 : Forces 14 118 13 [1,3,0,6,10,8,11,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step139980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139982⟩, True.intro⟩, True.intro⟩, step139983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99020 : Forces 14 118 13 [1,3,0,6,10,8,11,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57824 : Forces 14 118 12 [1,3,0,6,10,8,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99018⟩, True.intro⟩, step99019⟩, step99020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57825 : Forces 14 118 12 [1,3,0,6,10,8,0,11,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step57826 : Forces 14 118 12 [1,3,0,6,10,8,0,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step57827 : Forces 14 118 12 [1,3,0,6,10,8,0,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step31513 : Forces 14 118 11 [1,3,0,6,10,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57824⟩, step57825⟩, True.intro⟩, step57826⟩, step57827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57828 : Forces 14 118 12 [1,3,0,6,0,8,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57829 : Forces 14 118 12 [1,3,11,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdaa529225081a2948),(1,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step99021 : Forces 14 118 13 [1,3,0,6,11,8,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99022 : Forces 14 118 13 [1,3,12,6,11,8,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step139984 : Forces 14 118 14 [1,3,0,6,11,8,10,12,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step139985 : Forces 14 118 14 [1,3,13,6,11,8,10,12,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step139986 : Forces 14 118 14 [1,3,0,6,11,8,10,12,9,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step139987 : Forces 14 118 14 [1,3,0,6,11,8,10,12,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99023 : Forces 14 118 13 [1,3,0,6,11,8,10,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step139984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139986⟩, step139987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139988 : Forces 14 118 14 [1,3,0,6,11,8,10,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step139989 : Forces 14 118 14 [1,3,13,6,11,8,10,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step139990 : Forces 14 118 14 [1,3,0,6,11,8,10,13,9,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step139991 : Forces 14 118 14 [1,3,0,6,11,8,10,0,9,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99024 : Forces 14 118 13 [1,3,0,6,11,8,10,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step139988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139990⟩, True.intro⟩, True.intro⟩, step139991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99025 : Forces 14 118 13 [1,3,0,6,11,8,10,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57830 : Forces 14 118 12 [1,3,0,6,11,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99023⟩, True.intro⟩, step99024⟩, step99025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99026 : Forces 14 118 13 [1,3,0,6,0,8,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99027 : Forces 14 118 13 [1,3,12,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step99028 : Forces 14 118 13 [1,3,0,6,12,8,10,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99029 : Forces 14 118 13 [1,3,0,6,0,8,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step139992 : Forces 14 118 14 [1,3,0,6,0,8,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step139993 : Forces 14 118 14 [1,3,13,6,0,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139994 : Forces 14 118 14 [1,3,0,6,13,8,10,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step139995 : Forces 14 118 14 [1,3,0,6,0,8,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step99030 : Forces 14 118 13 [1,3,0,6,0,8,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step139992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139993⟩, True.intro⟩, step139994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57831 : Forces 14 118 12 [1,3,0,6,0,8,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99027⟩, True.intro⟩, step99028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99029⟩, step99030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99031 : Forces 14 118 13 [1,3,0,6,0,8,10,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99032 : Forces 14 118 13 [1,3,12,6,0,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99033 : Forces 14 118 13 [1,3,0,6,12,8,10,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step139996 : Forces 14 118 14 [1,3,0,6,0,8,10,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step139997 : Forces 14 118 14 [1,3,13,6,0,8,10,12,9,11,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step139998 : Forces 14 118 14 [1,3,0,6,13,8,10,12,9,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139999 : Forces 14 118 14 [1,3,0,6,0,8,10,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99034 : Forces 14 118 13 [1,3,0,6,0,8,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step139996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139997⟩, True.intro⟩, step139998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99035 : Forces 14 118 13 [1,3,0,6,0,8,10,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57832 : Forces 14 118 12 [1,3,0,6,0,8,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99032⟩, True.intro⟩, step99033⟩, True.intro⟩, True.intro⟩, step99034⟩, True.intro⟩, True.intro⟩, step99035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57833 : Forces 14 118 12 [1,3,0,6,0,8,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31514 : Forces 14 118 11 [1,3,0,6,0,8,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57829⟩, True.intro⟩, step57830⟩, True.intro⟩, True.intro⟩, step57831⟩, True.intro⟩, step57832⟩, step57833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57834 : Forces 14 118 12 [1,3,0,6,0,8,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step57835 : Forces 14 118 12 [1,3,11,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step57836 : Forces 14 118 12 [1,3,0,6,11,8,0,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step57837 : Forces 14 118 12 [1,3,0,6,0,8,11,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step99036 : Forces 14 118 13 [1,3,0,6,0,8,0,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99037 : Forces 14 118 13 [1,3,12,6,0,8,0,10,9,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99038 : Forces 14 118 13 [1,3,0,6,12,8,0,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99039 : Forces 14 118 13 [1,3,0,6,0,8,12,10,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99040 : Forces 14 118 13 [1,3,0,6,0,8,0,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57838 : Forces 14 118 12 [1,3,0,6,0,8,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99037⟩, True.intro⟩, step99038⟩, True.intro⟩, step99039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99041 : Forces 14 118 13 [1,3,0,6,0,8,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99042 : Forces 14 118 13 [1,3,12,6,0,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99043 : Forces 14 118 13 [1,3,0,6,12,8,0,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140000 : Forces 14 118 14 [1,3,0,6,0,8,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140001 : Forces 14 118 14 [1,3,13,6,0,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140002 : Forces 14 118 14 [1,3,0,6,13,8,12,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140003 : Forces 14 118 14 [1,3,0,6,0,8,12,10,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step99044 : Forces 14 118 13 [1,3,0,6,0,8,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step140000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140001⟩, True.intro⟩, step140002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140004 : Forces 14 118 14 [1,3,0,6,0,8,0,10,9,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step140005 : Forces 14 118 14 [1,3,13,6,0,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140006 : Forces 14 118 14 [1,3,0,6,13,8,0,10,9,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step140007 : Forces 14 118 14 [1,3,0,6,0,8,13,10,9,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step99045 : Forces 14 118 13 [1,3,0,6,0,8,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step140004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140005⟩, True.intro⟩, step140006⟩, True.intro⟩, step140007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57839 : Forces 14 118 12 [1,3,0,6,0,8,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step99041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99042⟩, True.intro⟩, step99043⟩, True.intro⟩, step99044⟩, True.intro⟩, True.intro⟩, step99045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31515 : Forces 14 118 11 [1,3,0,6,0,8,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57835⟩, True.intro⟩, step57836⟩, True.intro⟩, step57837⟩, True.intro⟩, True.intro⟩, step57838⟩, step57839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57840 : Forces 14 118 12 [1,3,0,6,0,8,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step57841 : Forces 14 118 12 [1,3,11,6,0,8,0,0,9,10,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a2a990730f18a40a51852882942),(1667,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step57842 : Forces 14 118 12 [1,3,0,6,11,8,0,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step57843 : Forces 14 118 12 [1,3,0,6,0,8,11,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step99046 : Forces 14 118 13 [1,3,0,6,0,8,0,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99047 : Forces 14 118 13 [1,3,12,6,0,8,0,11,9,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a3148)] ?_
  decide +kernel

theorem step99048 : Forces 14 118 13 [1,3,0,6,12,8,0,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99049 : Forces 14 118 13 [1,3,0,6,0,8,12,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99050 : Forces 14 118 13 [1,3,0,6,0,8,0,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step57844 : Forces 14 118 12 [1,3,0,6,0,8,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step99046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99047⟩, True.intro⟩, step99048⟩, True.intro⟩, step99049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57845 : Forces 14 118 12 [1,3,0,6,0,8,0,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31516 : Forces 14 118 11 [1,3,0,6,0,8,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step57840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57841⟩, True.intro⟩, step57842⟩, True.intro⟩, step57843⟩, step57844⟩, True.intro⟩, True.intro⟩, step57845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57846 : Forces 14 118 12 [1,3,0,6,0,8,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57847 : Forces 14 118 12 [1,3,11,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step57848 : Forces 14 118 12 [1,3,0,6,11,8,0,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99051 : Forces 14 118 13 [1,3,0,6,0,8,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99052 : Forces 14 118 13 [1,3,12,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140008 : Forces 14 118 14 [1,3,0,6,12,8,11,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140009 : Forces 14 118 14 [1,3,13,6,12,8,11,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165176 : Forces 14 118 15 [1,3,0,6,12,8,11,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165177 : Forces 14 118 15 [1,3,14,6,12,8,11,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165178 : Forces 14 118 15 [1,3,0,6,12,8,11,13,9,14,10,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step140010 : Forces 14 118 14 [1,3,0,6,12,8,11,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step165176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140011 : Forces 14 118 14 [1,3,0,6,12,8,11,0,9,13,10,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step99053 : Forces 14 118 13 [1,3,0,6,12,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step140008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140010⟩, True.intro⟩, step140011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140012 : Forces 14 118 14 [1,3,0,6,0,8,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140013 : Forces 14 118 14 [1,3,13,6,0,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140014 : Forces 14 118 14 [1,3,0,6,13,8,11,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140015 : Forces 14 118 14 [1,3,0,6,0,8,11,12,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step99054 : Forces 14 118 13 [1,3,0,6,0,8,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step140012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140013⟩, True.intro⟩, step140014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99055 : Forces 14 118 13 [1,3,0,6,0,8,11,0,9,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57849 : Forces 14 118 12 [1,3,0,6,0,8,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step99051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99052⟩, True.intro⟩, step99053⟩, True.intro⟩, True.intro⟩, step99054⟩, True.intro⟩, step99055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99056 : Forces 14 118 13 [1,3,0,6,0,8,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99057 : Forces 14 118 13 [1,3,12,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step99058 : Forces 14 118 13 [1,3,0,6,12,8,0,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99059 : Forces 14 118 13 [1,3,0,6,0,8,12,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99060 : Forces 14 118 13 [1,3,0,6,0,8,0,11,9,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57850 : Forces 14 118 12 [1,3,0,6,0,8,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step99056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99057⟩, True.intro⟩, step99058⟩, True.intro⟩, step99059⟩, True.intro⟩, True.intro⟩, step99060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57851 : Forces 14 118 12 [1,3,0,6,0,8,0,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31517 : Forces 14 118 11 [1,3,0,6,0,8,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step57846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57847⟩, True.intro⟩, step57848⟩, True.intro⟩, step57849⟩, step57850⟩, True.intro⟩, step57851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17269 : Forces 14 118 10 [1,3,0,6,0,8,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31512⟩, True.intro⟩, step31513⟩, True.intro⟩, step31514⟩, step31515⟩, True.intro⟩, step31516⟩, step31517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31518 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step31519 : Forces 14 118 11 [1,3,10,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1b2d6a2a9a239cc3462902946),(1429,p 0xd96b5154d11ce61a2948),(714,p 0x18b5954d11ce61a2948),(1429,p 0x94a439ce)] ?_
  decide +kernel

theorem step57852 : Forces 14 118 12 [1,3,0,6,10,8,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step57853 : Forces 14 118 12 [1,3,11,6,10,8,0,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step99061 : Forces 14 118 13 [1,3,0,6,10,8,11,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99062 : Forces 14 118 13 [1,3,12,6,10,8,11,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step140016 : Forces 14 118 14 [1,3,0,6,10,8,11,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140017 : Forces 14 118 14 [1,3,13,6,10,8,11,12,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step140018 : Forces 14 118 14 [1,3,0,6,10,8,11,12,13,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step140019 : Forces 14 118 14 [1,3,0,6,10,8,11,12,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step99063 : Forces 14 118 13 [1,3,0,6,10,8,11,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140018⟩, True.intro⟩, step140019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140020 : Forces 14 118 14 [1,3,0,6,10,8,11,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step140021 : Forces 14 118 14 [1,3,13,6,10,8,11,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step140022 : Forces 14 118 14 [1,3,0,6,10,8,11,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step140023 : Forces 14 118 14 [1,3,0,6,10,8,11,0,12,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step99064 : Forces 14 118 13 [1,3,0,6,10,8,11,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140022⟩, True.intro⟩, True.intro⟩, step140023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99065 : Forces 14 118 13 [1,3,0,6,10,8,11,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57854 : Forces 14 118 12 [1,3,0,6,10,8,11,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99063⟩, step99064⟩, True.intro⟩, step99065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99066 : Forces 14 118 13 [1,3,0,6,10,8,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99067 : Forces 14 118 13 [1,3,12,6,10,8,0,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step140024 : Forces 14 118 14 [1,3,0,6,10,8,12,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140025 : Forces 14 118 14 [1,3,13,6,10,8,12,11,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step140026 : Forces 14 118 14 [1,3,0,6,10,8,12,11,13,9,0,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step140027 : Forces 14 118 14 [1,3,0,6,10,8,12,11,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99068 : Forces 14 118 13 [1,3,0,6,10,8,12,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140026⟩, True.intro⟩, step140027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99069 : Forces 14 118 13 [1,3,0,6,10,8,0,11,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step140028 : Forces 14 118 14 [1,3,0,6,10,8,0,11,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step140029 : Forces 14 118 14 [1,3,13,6,10,8,0,11,0,9,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140030 : Forces 14 118 14 [1,3,0,6,10,8,13,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step140031 : Forces 14 118 14 [1,3,0,6,10,8,0,11,13,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step99070 : Forces 14 118 13 [1,3,0,6,10,8,0,11,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step140028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140030⟩, True.intro⟩, step140031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57855 : Forces 14 118 12 [1,3,0,6,10,8,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99068⟩, True.intro⟩, step99069⟩, True.intro⟩, step99070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57856 : Forces 14 118 12 [1,3,0,6,10,8,0,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step57857 : Forces 14 118 12 [1,3,0,6,10,8,0,0,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step31520 : Forces 14 118 11 [1,3,0,6,10,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step57852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57854⟩, step57855⟩, step57856⟩, True.intro⟩, step57857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57858 : Forces 14 118 12 [1,3,0,6,0,8,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57859 : Forces 14 118 12 [1,3,11,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(2,p 0x365ad455321071a2948),(1,p 0x5ad655121071a2948)] ?_
  decide +kernel

theorem step99071 : Forces 14 118 13 [1,3,0,6,11,8,10,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99072 : Forces 14 118 13 [1,3,12,6,11,8,10,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step140032 : Forces 14 118 14 [1,3,0,6,11,8,10,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140033 : Forces 14 118 14 [1,3,13,6,11,8,10,12,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step140034 : Forces 14 118 14 [1,3,0,6,11,8,10,12,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step140035 : Forces 14 118 14 [1,3,0,6,11,8,10,12,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99073 : Forces 14 118 13 [1,3,0,6,11,8,10,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140034⟩, True.intro⟩, step140035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140036 : Forces 14 118 14 [1,3,0,6,11,8,10,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step140037 : Forces 14 118 14 [1,3,13,6,11,8,10,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step140038 : Forces 14 118 14 [1,3,0,6,11,8,10,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step140039 : Forces 14 118 14 [1,3,0,6,11,8,10,0,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99074 : Forces 14 118 13 [1,3,0,6,11,8,10,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140038⟩, True.intro⟩, True.intro⟩, step140039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99075 : Forces 14 118 13 [1,3,0,6,11,8,10,0,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57860 : Forces 14 118 12 [1,3,0,6,11,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99073⟩, step99074⟩, True.intro⟩, step99075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99076 : Forces 14 118 13 [1,3,0,6,0,8,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99077 : Forces 14 118 13 [1,3,12,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step99078 : Forces 14 118 13 [1,3,0,6,12,8,10,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step99079 : Forces 14 118 13 [1,3,0,6,0,8,10,11,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step99080 : Forces 14 118 13 [1,3,0,6,0,8,10,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step57861 : Forces 14 118 12 [1,3,0,6,0,8,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99077⟩, True.intro⟩, step99078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99079⟩, True.intro⟩, step99080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99081 : Forces 14 118 13 [1,3,0,6,0,8,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99082 : Forces 14 118 13 [1,3,12,6,0,8,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99083 : Forces 14 118 13 [1,3,0,6,12,8,10,0,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step140040 : Forces 14 118 14 [1,3,0,6,0,8,10,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140041 : Forces 14 118 14 [1,3,13,6,0,8,10,12,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step165179 : Forces 14 118 15 [1,3,0,6,13,8,10,12,11,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165180 : Forces 14 118 15 [1,3,14,6,13,8,10,12,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step165181 : Forces 14 118 15 [1,3,0,6,13,8,10,12,11,9,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step140042 : Forces 14 118 14 [1,3,0,6,13,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step165179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140043 : Forces 14 118 14 [1,3,0,6,0,8,10,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99084 : Forces 14 118 13 [1,3,0,6,0,8,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step140040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140041⟩, True.intro⟩, step140042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99085 : Forces 14 118 13 [1,3,0,6,0,8,10,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57862 : Forces 14 118 12 [1,3,0,6,0,8,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99082⟩, True.intro⟩, step99083⟩, True.intro⟩, True.intro⟩, step99084⟩, True.intro⟩, True.intro⟩, step99085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57863 : Forces 14 118 12 [1,3,0,6,0,8,10,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31521 : Forces 14 118 11 [1,3,0,6,0,8,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step57858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57859⟩, True.intro⟩, step57860⟩, True.intro⟩, True.intro⟩, step57861⟩, step57862⟩, True.intro⟩, step57863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57864 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step57865 : Forces 14 118 12 [1,3,11,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step99086 : Forces 14 118 13 [1,3,0,6,11,8,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99087 : Forces 14 118 13 [1,3,12,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step140044 : Forces 14 118 14 [1,3,0,6,11,8,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140045 : Forces 14 118 14 [1,3,13,6,11,8,12,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step140046 : Forces 14 118 14 [1,3,0,6,11,8,12,10,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step140047 : Forces 14 118 14 [1,3,0,6,11,8,12,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99088 : Forces 14 118 13 [1,3,0,6,11,8,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140046⟩, True.intro⟩, step140047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99089 : Forces 14 118 13 [1,3,0,6,11,8,0,10,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99090 : Forces 14 118 13 [1,3,0,6,11,8,0,10,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step57866 : Forces 14 118 12 [1,3,0,6,11,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99088⟩, True.intro⟩, step99089⟩, True.intro⟩, step99090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99091 : Forces 14 118 13 [1,3,0,6,0,8,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99092 : Forces 14 118 13 [1,3,12,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step140048 : Forces 14 118 14 [1,3,0,6,12,8,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140049 : Forces 14 118 14 [1,3,13,6,12,8,11,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step165182 : Forces 14 118 15 [1,3,0,6,12,8,11,10,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165183 : Forces 14 118 15 [1,3,14,6,12,8,11,10,13,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step165184 : Forces 14 118 15 [1,3,0,6,12,8,11,10,13,9,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step140050 : Forces 14 118 14 [1,3,0,6,12,8,11,10,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step165182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140051 : Forces 14 118 14 [1,3,0,6,12,8,11,10,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99093 : Forces 14 118 13 [1,3,0,6,12,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140050⟩, True.intro⟩, step140051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99094 : Forces 14 118 13 [1,3,0,6,0,8,11,10,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step99095 : Forces 14 118 13 [1,3,0,6,0,8,11,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57867 : Forces 14 118 12 [1,3,0,6,0,8,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99092⟩, True.intro⟩, step99093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99094⟩, True.intro⟩, step99095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99096 : Forces 14 118 13 [1,3,0,6,0,8,0,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99097 : Forces 14 118 13 [1,3,12,6,0,8,0,10,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99098 : Forces 14 118 13 [1,3,0,6,12,8,0,10,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99099 : Forces 14 118 13 [1,3,0,6,0,8,12,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99100 : Forces 14 118 13 [1,3,0,6,0,8,0,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step57868 : Forces 14 118 12 [1,3,0,6,0,8,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99097⟩, True.intro⟩, step99098⟩, True.intro⟩, step99099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99101 : Forces 14 118 13 [1,3,0,6,0,8,0,10,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step99102 : Forces 14 118 13 [1,3,12,6,0,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99103 : Forces 14 118 13 [1,3,0,6,12,8,0,10,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step99104 : Forces 14 118 13 [1,3,0,6,0,8,12,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step99105 : Forces 14 118 13 [1,3,0,6,0,8,0,10,12,9,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57869 : Forces 14 118 12 [1,3,0,6,0,8,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step99101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99102⟩, True.intro⟩, step99103⟩, True.intro⟩, step99104⟩, True.intro⟩, step99105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31522 : Forces 14 118 11 [1,3,0,6,0,8,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step57864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57865⟩, True.intro⟩, step57866⟩, True.intro⟩, step57867⟩, True.intro⟩, step57868⟩, True.intro⟩, step57869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57870 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step57871 : Forces 14 118 12 [1,3,11,6,0,8,0,0,10,9,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step57872 : Forces 14 118 12 [1,3,0,6,11,8,0,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step57873 : Forces 14 118 12 [1,3,0,6,0,8,11,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step99106 : Forces 14 118 13 [1,3,0,6,0,8,0,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99107 : Forces 14 118 13 [1,3,12,6,0,8,0,11,10,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99108 : Forces 14 118 13 [1,3,0,6,12,8,0,11,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step140052 : Forces 14 118 14 [1,3,0,6,0,8,12,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140053 : Forces 14 118 14 [1,3,13,6,0,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140054 : Forces 14 118 14 [1,3,0,6,13,8,12,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140055 : Forces 14 118 14 [1,3,0,6,0,8,12,11,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99109 : Forces 14 118 13 [1,3,0,6,0,8,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step140052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140053⟩, True.intro⟩, step140054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99110 : Forces 14 118 13 [1,3,0,6,0,8,0,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step57874 : Forces 14 118 12 [1,3,0,6,0,8,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step99106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99107⟩, True.intro⟩, step99108⟩, True.intro⟩, step99109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57875 : Forces 14 118 12 [1,3,0,6,0,8,0,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31523 : Forces 14 118 11 [1,3,0,6,0,8,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step57870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57871⟩, True.intro⟩, step57872⟩, True.intro⟩, step57873⟩, step57874⟩, True.intro⟩, True.intro⟩, step57875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31524 : Forces 14 118 11 [1,3,0,6,0,8,0,0,0,9,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17270 : Forces 14 118 10 [1,3,0,6,0,8,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31519⟩, True.intro⟩, step31520⟩, True.intro⟩, step31521⟩, step31522⟩, step31523⟩, True.intro⟩, step31524⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
