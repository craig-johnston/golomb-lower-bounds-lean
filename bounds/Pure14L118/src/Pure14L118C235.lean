import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28236 : Forces 14 118 11 [1,3,0,0,0,5,0,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step52053 : Forces 14 118 12 [1,3,10,0,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step52054 : Forces 14 118 12 [1,3,10,11,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52055 : Forces 14 118 12 [1,3,10,0,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52056 : Forces 14 118 12 [1,3,10,0,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step91006 : Forces 14 118 13 [1,3,10,0,0,5,0,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91007 : Forces 14 118 13 [1,3,10,12,0,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(2,p 0xd96b51120e61a2948),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step91008 : Forces 14 118 13 [1,3,10,0,12,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91009 : Forces 14 118 13 [1,3,10,0,0,5,12,7,9,11,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step91010 : Forces 14 118 13 [1,3,10,0,0,5,0,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52057 : Forces 14 118 12 [1,3,10,0,0,5,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step91006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91007⟩, step91008⟩, True.intro⟩, step91009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52058 : Forces 14 118 12 [1,3,10,0,0,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 10001 [(870,p 0x1b2d4914a41320e61a68841842082102),(434,p 0xb94a4911ce61a58841842082102),(870,p 0x14a5111ce61a2108),(1739,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step28237 : Forces 14 118 11 [1,3,10,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step52053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52054⟩, step52055⟩, True.intro⟩, step52056⟩, True.intro⟩, True.intro⟩, step52057⟩, step52058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52059 : Forces 14 118 12 [1,3,0,10,0,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step52060 : Forces 14 118 12 [1,3,11,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52061 : Forces 14 118 12 [1,3,0,10,11,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52062 : Forces 14 118 12 [1,3,0,10,0,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step91011 : Forces 14 118 13 [1,3,0,10,0,5,0,7,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91012 : Forces 14 118 13 [1,3,12,10,0,5,0,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91013 : Forces 14 118 13 [1,3,0,10,12,5,0,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step91014 : Forces 14 118 13 [1,3,0,10,0,5,12,7,9,11,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xd9ab50d5a46ad02d6726414834618830c2),(834,p 0x1b356a1e314824418820c2),(166,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step91015 : Forces 14 118 13 [1,3,0,10,0,5,0,7,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52063 : Forces 14 118 12 [1,3,0,10,0,5,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step91011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91012⟩, True.intro⟩, step91013⟩, True.intro⟩, step91014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91016 : Forces 14 118 13 [1,3,0,10,0,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91017 : Forces 14 118 13 [1,3,12,10,0,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91018 : Forces 14 118 13 [1,3,0,10,12,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step91019 : Forces 14 118 13 [1,3,0,10,0,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step91020 : Forces 14 118 13 [1,3,0,10,0,5,0,7,9,12,11,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step52064 : Forces 14 118 12 [1,3,0,10,0,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step91016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91017⟩, True.intro⟩, step91018⟩, True.intro⟩, step91019⟩, True.intro⟩, True.intro⟩, step91020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28238 : Forces 14 118 11 [1,3,0,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step52059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52060⟩, True.intro⟩, step52061⟩, True.intro⟩, step52062⟩, True.intro⟩, True.intro⟩, step52063⟩, step52064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52065 : Forces 14 118 12 [1,3,0,0,10,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step52066 : Forces 14 118 12 [1,3,11,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step52067 : Forces 14 118 12 [1,3,0,11,10,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step52068 : Forces 14 118 12 [1,3,0,0,10,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step52069 : Forces 14 118 12 [1,3,0,0,10,5,0,7,9,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step91021 : Forces 14 118 13 [1,3,0,0,10,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step91022 : Forces 14 118 13 [1,3,12,0,10,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91023 : Forces 14 118 13 [1,3,0,12,10,5,0,7,9,0,11,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step91024 : Forces 14 118 13 [1,3,0,0,10,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step91025 : Forces 14 118 13 [1,3,0,0,10,5,0,7,9,12,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1528e612728f34618830c2),(370,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step52070 : Forces 14 118 12 [1,3,0,0,10,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step91021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91022⟩, step91023⟩, True.intro⟩, True.intro⟩, step91024⟩, True.intro⟩, True.intro⟩, step91025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28239 : Forces 14 118 11 [1,3,0,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step52065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52066⟩, step52067⟩, True.intro⟩, True.intro⟩, step52068⟩, True.intro⟩, True.intro⟩, step52069⟩, step52070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28240 : Forces 14 118 11 [1,3,0,0,0,5,10,7,9,0,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step52071 : Forces 14 118 12 [1,3,0,0,0,5,0,7,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91026 : Forces 14 118 13 [1,3,11,0,0,5,0,7,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91027 : Forces 14 118 13 [1,3,11,12,0,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91028 : Forces 14 118 13 [1,3,11,0,12,5,0,7,9,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91029 : Forces 14 118 13 [1,3,11,0,0,5,12,7,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91030 : Forces 14 118 13 [1,3,11,0,0,5,0,7,9,10,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step52072 : Forces 14 118 12 [1,3,11,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step91026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91027⟩, step91028⟩, True.intro⟩, step91029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91031 : Forces 14 118 13 [1,3,0,11,0,5,0,7,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91032 : Forces 14 118 13 [1,3,12,11,0,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91033 : Forces 14 118 13 [1,3,0,11,12,5,0,7,9,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step91034 : Forces 14 118 13 [1,3,0,11,0,5,12,7,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91035 : Forces 14 118 13 [1,3,0,11,0,5,0,7,9,10,12,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step52073 : Forces 14 118 12 [1,3,0,11,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step91031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91032⟩, True.intro⟩, step91033⟩, True.intro⟩, step91034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52074 : Forces 14 118 12 [1,3,0,0,11,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step52075 : Forces 14 118 12 [1,3,0,0,0,5,11,7,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step52076 : Forces 14 118 12 [1,3,0,0,0,5,0,7,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28241 : Forces 14 118 11 [1,3,0,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step52071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52072⟩, step52073⟩, step52074⟩, True.intro⟩, step52075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28242 : Forces 14 118 11 [1,3,0,0,0,5,0,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step14941 : Forces 14 118 10 [1,3,0,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28237⟩, step28238⟩, step28239⟩, True.intro⟩, step28240⟩, True.intro⟩, True.intro⟩, step28241⟩, step28242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28243 : Forces 14 118 11 [1,3,0,0,0,5,0,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step52077 : Forces 14 118 12 [1,3,10,0,0,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step52078 : Forces 14 118 12 [1,3,10,11,0,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step91036 : Forces 14 118 13 [1,3,10,0,11,5,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step91037 : Forces 14 118 13 [1,3,10,12,11,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step91038 : Forces 14 118 13 [1,3,10,0,11,5,12,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174180 : Forces 14 118 16 [1,3,10,0,11,5,0,7,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174181 : Forces 14 118 16 [1,3,10,15,11,5,0,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step185038 : Forces 14 118 18 [1,3,10,0,11,5,15,7,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185039 : Forces 14 118 18 [1,3,10,17,11,5,15,7,12,9,0,6,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step185040 : Forces 14 118 18 [1,3,10,0,11,5,15,7,12,9,17,6,2] [] Required := by
  refine collision 6 9 9 13 34 ?_
  decide +kernel

theorem step181049 : Forces 14 118 17 [1,3,10,0,11,5,15,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step185038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174182 : Forces 14 118 16 [1,3,10,0,11,5,15,7,12,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181049
  decide +kernel

theorem step174183 : Forces 14 118 16 [1,3,10,0,11,5,0,7,12,9,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step161916 : Forces 14 118 15 [1,3,10,0,11,5,0,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step174180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174181⟩, True.intro⟩, True.intro⟩, step174182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135062 : Forces 14 118 14 [1,3,10,0,11,5,0,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161916
  decide +kernel

theorem step91039 : Forces 14 118 13 [1,3,10,0,11,5,0,7,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135062
  decide +kernel

theorem step174184 : Forces 14 118 16 [1,3,10,0,11,5,0,7,0,9,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174185 : Forces 14 118 16 [1,3,10,15,11,5,0,7,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step174186 : Forces 14 118 16 [1,3,10,0,11,5,15,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step185041 : Forces 14 118 18 [1,3,10,0,11,5,0,7,15,9,12,6,2] [17] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step185042 : Forces 14 118 18 [1,3,10,17,11,5,0,7,15,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step185043 : Forces 14 118 18 [1,3,10,0,11,5,17,7,15,9,12,6,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step181050 : Forces 14 118 17 [1,3,10,0,11,5,0,7,15,9,12,6,2] [] Required := by
  refine splitGap ?_ step185041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185042⟩, True.intro⟩, True.intro⟩, step185043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174187 : Forces 14 118 16 [1,3,10,0,11,5,0,7,15,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step181050
  decide +kernel

theorem step161917 : Forces 14 118 15 [1,3,10,0,11,5,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step174184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174185⟩, True.intro⟩, True.intro⟩, step174186⟩, True.intro⟩, step174187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135063 : Forces 14 118 14 [1,3,10,0,11,5,0,7,0,9,12,6,2] [] Required := by
  refine advance 0 3 ?_ step161917
  decide +kernel

theorem step91040 : Forces 14 118 13 [1,3,10,0,11,5,0,7,0,9,12,6,2] [] Required := by
  refine advance 1 3 ?_ step135063
  decide +kernel

theorem step52079 : Forces 14 118 12 [1,3,10,0,11,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91037⟩, True.intro⟩, True.intro⟩, step91038⟩, True.intro⟩, step91039⟩, True.intro⟩, step91040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91041 : Forces 14 118 13 [1,3,10,0,0,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step91042 : Forces 14 118 13 [1,3,10,12,0,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step91043 : Forces 14 118 13 [1,3,10,0,12,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step91044 : Forces 14 118 13 [1,3,10,0,0,5,11,7,12,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step91045 : Forces 14 118 13 [1,3,10,0,0,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52080 : Forces 14 118 12 [1,3,10,0,0,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91042⟩, step91043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91044⟩, True.intro⟩, step91045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91046 : Forces 14 118 13 [1,3,10,0,0,5,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91047 : Forces 14 118 13 [1,3,10,12,0,5,0,7,11,9,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(263,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(1053,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step174188 : Forces 14 118 16 [1,3,10,0,12,5,0,7,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174189 : Forces 14 118 16 [1,3,10,15,12,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step174190 : Forces 14 118 16 [1,3,10,0,12,5,15,7,11,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step181051 : Forces 14 118 17 [1,3,10,0,12,5,0,7,11,9,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181052 : Forces 14 118 17 [1,3,10,16,12,5,0,7,11,9,15,6,2] [] Required := by
  refine collision 0 4 9 12 30 ?_
  decide +kernel

theorem step181053 : Forces 14 118 17 [1,3,10,0,12,5,16,7,11,9,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step174191 : Forces 14 118 16 [1,3,10,0,12,5,0,7,11,9,15,6,2] [] Required := by
  refine splitGap ?_ step181051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181052⟩, True.intro⟩, True.intro⟩, step181053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161918 : Forces 14 118 15 [1,3,10,0,12,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step174188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174189⟩, True.intro⟩, True.intro⟩, step174190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135064 : Forces 14 118 14 [1,3,10,0,12,5,0,7,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step161918
  decide +kernel

theorem step91048 : Forces 14 118 13 [1,3,10,0,12,5,0,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135064
  decide +kernel

theorem step91049 : Forces 14 118 13 [1,3,10,0,0,5,12,7,11,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step91050 : Forces 14 118 13 [1,3,10,0,0,5,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52081 : Forces 14 118 12 [1,3,10,0,0,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step91046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91047⟩, step91048⟩, True.intro⟩, step91049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52082 : Forces 14 118 12 [1,3,10,0,0,5,0,7,0,9,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step28244 : Forces 14 118 11 [1,3,10,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step52077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52078⟩, step52079⟩, True.intro⟩, step52080⟩, True.intro⟩, step52081⟩, True.intro⟩, step52082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52083 : Forces 14 118 12 [1,3,0,10,0,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52084 : Forces 14 118 12 [1,3,11,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step91051 : Forces 14 118 13 [1,3,0,10,11,5,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91052 : Forces 14 118 13 [1,3,12,10,11,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step91053 : Forces 14 118 13 [1,3,0,10,11,5,12,7,0,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91054 : Forces 14 118 13 [1,3,0,10,11,5,0,7,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step91055 : Forces 14 118 13 [1,3,0,10,11,5,0,7,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step52085 : Forces 14 118 12 [1,3,0,10,11,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91053⟩, True.intro⟩, step91054⟩, True.intro⟩, step91055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91056 : Forces 14 118 13 [1,3,0,10,0,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91057 : Forces 14 118 13 [1,3,12,10,0,5,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91058 : Forces 14 118 13 [1,3,0,10,12,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91059 : Forces 14 118 13 [1,3,0,10,0,5,11,7,12,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step91060 : Forces 14 118 13 [1,3,0,10,0,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52086 : Forces 14 118 12 [1,3,0,10,0,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91057⟩, True.intro⟩, step91058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91059⟩, True.intro⟩, step91060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91061 : Forces 14 118 13 [1,3,0,10,0,5,0,7,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step135065 : Forces 14 118 14 [1,3,12,10,0,5,0,7,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step135066 : Forces 14 118 14 [1,3,12,10,13,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step135067 : Forces 14 118 14 [1,3,12,10,0,5,13,7,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step135068 : Forces 14 118 14 [1,3,12,10,0,5,0,7,11,9,13,6,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step91062 : Forces 14 118 13 [1,3,12,10,0,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step135065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135066⟩, True.intro⟩, step135067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91063 : Forces 14 118 13 [1,3,0,10,12,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step91064 : Forces 14 118 13 [1,3,0,10,0,5,12,7,11,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step91065 : Forces 14 118 13 [1,3,0,10,0,5,0,7,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step52087 : Forces 14 118 12 [1,3,0,10,0,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step91061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91062⟩, True.intro⟩, step91063⟩, True.intro⟩, step91064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91066 : Forces 14 118 13 [1,3,0,10,0,5,0,7,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step91067 : Forces 14 118 13 [1,3,12,10,0,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step91068 : Forces 14 118 13 [1,3,0,10,12,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step91069 : Forces 14 118 13 [1,3,0,10,0,5,12,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step91070 : Forces 14 118 13 [1,3,0,10,0,5,0,7,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52088 : Forces 14 118 12 [1,3,0,10,0,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step91066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91067⟩, True.intro⟩, step91068⟩, True.intro⟩, step91069⟩, True.intro⟩, step91070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28245 : Forces 14 118 11 [1,3,0,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step52083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52084⟩, True.intro⟩, step52085⟩, True.intro⟩, step52086⟩, True.intro⟩, step52087⟩, True.intro⟩, step52088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52089 : Forces 14 118 12 [1,3,0,0,10,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step52090 : Forces 14 118 12 [1,3,11,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step91071 : Forces 14 118 13 [1,3,0,11,10,5,0,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91072 : Forces 14 118 13 [1,3,12,11,10,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step91073 : Forces 14 118 13 [1,3,0,11,10,5,12,7,0,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91074 : Forces 14 118 13 [1,3,0,11,10,5,0,7,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step91075 : Forces 14 118 13 [1,3,0,11,10,5,0,7,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step52091 : Forces 14 118 12 [1,3,0,11,10,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91073⟩, True.intro⟩, step91074⟩, True.intro⟩, step91075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91076 : Forces 14 118 13 [1,3,0,0,10,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step91077 : Forces 14 118 13 [1,3,12,0,10,5,11,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91078 : Forces 14 118 13 [1,3,0,12,10,5,11,7,0,9,0,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step91079 : Forces 14 118 13 [1,3,0,0,10,5,11,7,12,9,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step91080 : Forces 14 118 13 [1,3,0,0,10,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step52092 : Forces 14 118 12 [1,3,0,0,10,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step91076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91077⟩, step91078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91079⟩, True.intro⟩, step91080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52093 : Forces 14 118 12 [1,3,0,0,10,5,0,7,11,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step91081 : Forces 14 118 13 [1,3,0,0,10,5,0,7,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step91082 : Forces 14 118 13 [1,3,12,0,10,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step135069 : Forces 14 118 14 [1,3,0,12,10,5,0,7,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step135070 : Forces 14 118 14 [1,3,13,12,10,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135071 : Forces 14 118 14 [1,3,0,12,10,5,13,7,0,9,11,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step135072 : Forces 14 118 14 [1,3,0,12,10,5,0,7,13,9,11,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step91083 : Forces 14 118 13 [1,3,0,12,10,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step135069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135071⟩, True.intro⟩, step135072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91084 : Forces 14 118 13 [1,3,0,0,10,5,12,7,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step91085 : Forces 14 118 13 [1,3,0,0,10,5,0,7,12,9,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step52094 : Forces 14 118 12 [1,3,0,0,10,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step91081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91082⟩, step91083⟩, True.intro⟩, True.intro⟩, step91084⟩, True.intro⟩, step91085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28246 : Forces 14 118 11 [1,3,0,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step52089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52090⟩, step52091⟩, True.intro⟩, True.intro⟩, step52092⟩, True.intro⟩, step52093⟩, True.intro⟩, step52094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28247 : Forces 14 118 11 [1,3,0,0,0,5,10,7,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step52095 : Forces 14 118 12 [1,3,0,0,0,5,0,7,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step91086 : Forces 14 118 13 [1,3,11,0,0,5,0,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step91087 : Forces 14 118 13 [1,3,11,12,0,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91088 : Forces 14 118 13 [1,3,11,0,12,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91089 : Forces 14 118 13 [1,3,11,0,0,5,12,7,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91090 : Forces 14 118 13 [1,3,11,0,0,5,0,7,10,9,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step52096 : Forces 14 118 12 [1,3,11,0,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step91086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91087⟩, step91088⟩, True.intro⟩, step91089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91091 : Forces 14 118 13 [1,3,0,11,0,5,0,7,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step91092 : Forces 14 118 13 [1,3,12,11,0,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step91093 : Forces 14 118 13 [1,3,0,11,12,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91094 : Forces 14 118 13 [1,3,0,11,0,5,12,7,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step91095 : Forces 14 118 13 [1,3,0,11,0,5,0,7,10,9,12,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step52097 : Forces 14 118 12 [1,3,0,11,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step91091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91092⟩, True.intro⟩, step91093⟩, True.intro⟩, step91094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52098 : Forces 14 118 12 [1,3,0,0,11,5,0,7,10,9,0,6,2] [] Required := by
  refine priced 9998 [(308,p 0x366ad435691ab41728e614728f34618830c2),(461,p 0x366ad435691ab41528e612728f34618830c2),(154,p 0xb5ac39ce1c318818c2),(308,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step52099 : Forces 14 118 12 [1,3,0,0,0,5,11,7,10,9,0,6,2] [] Required := by
  refine priced 9999 [(222,p 0xd9ab50d5a46ad055134618830c2),(445,p 0x6cd5a85ad244d24418820c2),(666,p 0x366ad43cd24418820c2),(223,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step52100 : Forces 14 118 12 [1,3,0,0,0,5,0,7,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28248 : Forces 14 118 11 [1,3,0,0,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step52095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52096⟩, step52097⟩, step52098⟩, True.intro⟩, step52099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52101 : Forces 14 118 12 [1,3,0,0,0,5,0,7,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step52102 : Forces 14 118 12 [1,3,11,0,0,5,0,7,0,9,10,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step91096 : Forces 14 118 13 [1,3,0,11,0,5,0,7,0,9,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step91097 : Forces 14 118 13 [1,3,12,11,0,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135073 : Forces 14 118 14 [1,3,0,11,12,5,0,7,0,9,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step135074 : Forces 14 118 14 [1,3,13,11,12,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135075 : Forces 14 118 14 [1,3,0,11,12,5,13,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135076 : Forces 14 118 14 [1,3,0,11,12,5,0,7,13,9,10,6,2] [] Required := by
  refine priced 51 [(1,p 0xa94730939441c834618830c2),(3,p 0xa92730839441c834618830c2),(1,p 0x44839839ca1c318818c2)] ?_
  decide +kernel

theorem step91098 : Forces 14 118 13 [1,3,0,11,12,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step135073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135075⟩, True.intro⟩, step135076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91099 : Forces 14 118 13 [1,3,0,11,0,5,12,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step91100 : Forces 14 118 13 [1,3,0,11,0,5,0,7,12,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52103 : Forces 14 118 12 [1,3,0,11,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step91096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91097⟩, True.intro⟩, step91098⟩, True.intro⟩, step91099⟩, True.intro⟩, step91100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52104 : Forces 14 118 12 [1,3,0,0,11,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step52105 : Forces 14 118 12 [1,3,0,0,0,5,11,7,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step52106 : Forces 14 118 12 [1,3,0,0,0,5,0,7,11,9,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step28249 : Forces 14 118 11 [1,3,0,0,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step52101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52102⟩, step52103⟩, step52104⟩, True.intro⟩, step52105⟩, True.intro⟩, step52106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14942 : Forces 14 118 10 [1,3,0,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28244⟩, step28245⟩, step28246⟩, True.intro⟩, step28247⟩, True.intro⟩, step28248⟩, True.intro⟩, step28249⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
