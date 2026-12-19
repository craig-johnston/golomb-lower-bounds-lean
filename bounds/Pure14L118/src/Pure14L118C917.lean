import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40252 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step40253 : Forces 14 118 11 [1,6,10,8,9,0,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step77111 : Forces 14 118 12 [1,6,0,8,9,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step77112 : Forces 14 118 12 [1,6,11,8,9,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step125014 : Forces 14 118 13 [1,6,0,8,9,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125015 : Forces 14 118 13 [1,6,12,8,9,10,11,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step125016 : Forces 14 118 13 [1,6,0,8,9,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step125017 : Forces 14 118 13 [1,6,0,8,9,10,11,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125018 : Forces 14 118 13 [1,6,0,8,9,10,11,0,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77113 : Forces 14 118 12 [1,6,0,8,9,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125016⟩, True.intro⟩, step125017⟩, step125018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77114 : Forces 14 118 12 [1,6,0,8,9,10,0,11,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step77115 : Forces 14 118 12 [1,6,0,8,9,10,0,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125019 : Forces 14 118 13 [1,6,0,8,9,10,0,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125020 : Forces 14 118 13 [1,6,12,8,9,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156840 : Forces 14 118 14 [1,6,0,8,9,10,12,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156841 : Forces 14 118 14 [1,6,13,8,9,10,12,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156842 : Forces 14 118 14 [1,6,0,8,9,10,12,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156843 : Forces 14 118 14 [1,6,0,8,9,10,12,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step125021 : Forces 14 118 13 [1,6,0,8,9,10,12,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156842⟩, True.intro⟩, step156843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125022 : Forces 14 118 13 [1,6,0,8,9,10,0,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125023 : Forces 14 118 13 [1,6,0,8,9,10,0,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77116 : Forces 14 118 12 [1,6,0,8,9,10,0,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125021⟩, step125022⟩, True.intro⟩, step125023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40254 : Forces 14 118 11 [1,6,0,8,9,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77113⟩, step77114⟩, True.intro⟩, step77115⟩, step77116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77117 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77118 : Forces 14 118 12 [1,6,11,8,9,0,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step125024 : Forces 14 118 13 [1,6,0,8,9,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125025 : Forces 14 118 13 [1,6,12,8,9,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125026 : Forces 14 118 13 [1,6,0,8,9,11,10,12,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step125027 : Forces 14 118 13 [1,6,0,8,9,11,10,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125028 : Forces 14 118 13 [1,6,0,8,9,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77119 : Forces 14 118 12 [1,6,0,8,9,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125026⟩, True.intro⟩, step125027⟩, step125028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125029 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125030 : Forces 14 118 13 [1,6,12,8,9,0,10,11,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step125031 : Forces 14 118 13 [1,6,0,8,9,12,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125032 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125033 : Forces 14 118 13 [1,6,0,8,9,0,10,11,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77120 : Forces 14 118 12 [1,6,0,8,9,0,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125030⟩, True.intro⟩, True.intro⟩, step125031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125032⟩, step125033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77121 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125034 : Forces 14 118 13 [1,6,0,8,9,0,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125035 : Forces 14 118 13 [1,6,12,8,9,0,10,0,4,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step156844 : Forces 14 118 14 [1,6,0,8,9,12,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156845 : Forces 14 118 14 [1,6,13,8,9,12,10,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step156846 : Forces 14 118 14 [1,6,0,8,9,12,10,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156847 : Forces 14 118 14 [1,6,0,8,9,12,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125036 : Forces 14 118 13 [1,6,0,8,9,12,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156846⟩, True.intro⟩, step156847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125037 : Forces 14 118 13 [1,6,0,8,9,0,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125038 : Forces 14 118 13 [1,6,0,8,9,0,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77122 : Forces 14 118 12 [1,6,0,8,9,0,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125035⟩, True.intro⟩, True.intro⟩, step125036⟩, True.intro⟩, step125037⟩, True.intro⟩, step125038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40255 : Forces 14 118 11 [1,6,0,8,9,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77118⟩, True.intro⟩, True.intro⟩, step77119⟩, True.intro⟩, step77120⟩, True.intro⟩, step77121⟩, step77122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77123 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77124 : Forces 14 118 12 [1,6,11,8,9,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step77125 : Forces 14 118 12 [1,6,0,8,9,11,0,10,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125039 : Forces 14 118 13 [1,6,0,8,9,0,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125040 : Forces 14 118 13 [1,6,12,8,9,0,11,10,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step125041 : Forces 14 118 13 [1,6,0,8,9,12,11,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125042 : Forces 14 118 13 [1,6,0,8,9,0,11,10,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125043 : Forces 14 118 13 [1,6,0,8,9,0,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77126 : Forces 14 118 12 [1,6,0,8,9,0,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125040⟩, True.intro⟩, True.intro⟩, step125041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125042⟩, step125043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77127 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77128 : Forces 14 118 12 [1,6,0,8,9,0,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40256 : Forces 14 118 11 [1,6,0,8,9,0,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77124⟩, True.intro⟩, True.intro⟩, step77125⟩, step77126⟩, True.intro⟩, True.intro⟩, step77127⟩, step77128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40257 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step77129 : Forces 14 118 12 [1,6,0,8,9,0,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step77130 : Forces 14 118 12 [1,6,11,8,9,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step125044 : Forces 14 118 13 [1,6,0,8,9,11,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125045 : Forces 14 118 13 [1,6,12,8,9,11,0,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125046 : Forces 14 118 13 [1,6,0,8,9,11,12,0,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step125047 : Forces 14 118 13 [1,6,0,8,9,11,0,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step125048 : Forces 14 118 13 [1,6,0,8,9,11,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77131 : Forces 14 118 12 [1,6,0,8,9,11,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125046⟩, step125047⟩, True.intro⟩, step125048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125049 : Forces 14 118 13 [1,6,0,8,9,0,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125050 : Forces 14 118 13 [1,6,12,8,9,0,11,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b35492a4a0e4473143188),(2500,p 0x14a509420318c)] ?_
  decide +kernel

theorem step125051 : Forces 14 118 13 [1,6,0,8,9,12,11,0,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step171882 : Forces 14 118 15 [1,6,0,8,9,0,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171883 : Forces 14 118 15 [1,6,14,8,9,0,11,12,4,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c73143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step171884 : Forces 14 118 15 [1,6,0,8,9,14,11,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step171885 : Forces 14 118 15 [1,6,0,8,9,0,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step156848 : Forces 14 118 14 [1,6,0,8,9,0,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171883⟩, True.intro⟩, True.intro⟩, step171884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125052 : Forces 14 118 13 [1,6,0,8,9,0,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156848
  decide +kernel

theorem step125053 : Forces 14 118 13 [1,6,0,8,9,0,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77132 : Forces 14 118 12 [1,6,0,8,9,0,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125050⟩, True.intro⟩, True.intro⟩, step125051⟩, True.intro⟩, step125052⟩, True.intro⟩, step125053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77133 : Forces 14 118 12 [1,6,0,8,9,0,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77134 : Forces 14 118 12 [1,6,0,8,9,0,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40258 : Forces 14 118 11 [1,6,0,8,9,0,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77130⟩, True.intro⟩, True.intro⟩, step77131⟩, step77132⟩, step77133⟩, True.intro⟩, step77134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21613 : Forces 14 118 10 [1,6,0,8,9,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40253⟩, True.intro⟩, True.intro⟩, step40254⟩, step40255⟩, step40256⟩, True.intro⟩, step40257⟩, step40258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40259 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step40260 : Forces 14 118 11 [1,6,10,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6db35492aa92730f18a40c51852882942),(333,p 0xdaa52925531ce61a2948),(1000,p 0xdaa52924d11ce61a2948),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step77135 : Forces 14 118 12 [1,6,0,8,10,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step77136 : Forces 14 118 12 [1,6,11,8,10,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step125054 : Forces 14 118 13 [1,6,0,8,10,9,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step125055 : Forces 14 118 13 [1,6,12,8,10,9,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step125056 : Forces 14 118 13 [1,6,0,8,10,9,11,12,4,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step125057 : Forces 14 118 13 [1,6,0,8,10,9,11,0,4,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step156849 : Forces 14 118 14 [1,6,0,8,10,9,11,0,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156850 : Forces 14 118 14 [1,6,13,8,10,9,11,0,4,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step156851 : Forces 14 118 14 [1,6,0,8,10,9,11,13,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step156852 : Forces 14 118 14 [1,6,0,8,10,9,11,0,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125058 : Forces 14 118 13 [1,6,0,8,10,9,11,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step156849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156851⟩, True.intro⟩, step156852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77137 : Forces 14 118 12 [1,6,0,8,10,9,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125056⟩, True.intro⟩, step125057⟩, step125058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77138 : Forces 14 118 12 [1,6,0,8,10,9,0,11,4,0,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step77139 : Forces 14 118 12 [1,6,0,8,10,9,0,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125059 : Forces 14 118 13 [1,6,0,8,10,9,0,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125060 : Forces 14 118 13 [1,6,12,8,10,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step156853 : Forces 14 118 14 [1,6,0,8,10,9,12,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156854 : Forces 14 118 14 [1,6,13,8,10,9,12,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step179937 : Forces 14 118 16 [1,6,0,8,10,9,12,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step179938 : Forces 14 118 16 [1,6,15,8,10,9,12,13,4,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step179939 : Forces 14 118 16 [1,6,0,8,10,9,12,13,4,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171886 : Forces 14 118 15 [1,6,0,8,10,9,12,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156855 : Forces 14 118 14 [1,6,0,8,10,9,12,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171886
  decide +kernel

theorem step156856 : Forces 14 118 14 [1,6,0,8,10,9,12,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step125061 : Forces 14 118 13 [1,6,0,8,10,9,12,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156855⟩, True.intro⟩, step156856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125062 : Forces 14 118 13 [1,6,0,8,10,9,0,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125063 : Forces 14 118 13 [1,6,0,8,10,9,0,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77140 : Forces 14 118 12 [1,6,0,8,10,9,0,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125061⟩, step125062⟩, True.intro⟩, step125063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40261 : Forces 14 118 11 [1,6,0,8,10,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77137⟩, step77138⟩, True.intro⟩, step77139⟩, step77140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77141 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77142 : Forces 14 118 12 [1,6,11,8,0,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step77143 : Forces 14 118 12 [1,6,0,8,11,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step125064 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125065 : Forces 14 118 13 [1,6,12,8,0,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125066 : Forces 14 118 13 [1,6,0,8,12,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125067 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step125068 : Forces 14 118 13 [1,6,0,8,0,9,10,11,4,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step77144 : Forces 14 118 12 [1,6,0,8,0,9,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125065⟩, True.intro⟩, step125066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125067⟩, step125068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77145 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(175,p 0x366ad4356936520e290622394834518828c2),(702,p 0x366ad435692a520e29061e394834518828c2),(176,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step125069 : Forces 14 118 13 [1,6,0,8,0,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125070 : Forces 14 118 13 [1,6,12,8,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step156857 : Forces 14 118 14 [1,6,0,8,12,9,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156858 : Forces 14 118 14 [1,6,13,8,12,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179940 : Forces 14 118 16 [1,6,0,8,12,9,10,13,4,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step179941 : Forces 14 118 16 [1,6,15,8,12,9,10,13,4,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step179942 : Forces 14 118 16 [1,6,0,8,12,9,10,13,4,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171887 : Forces 14 118 15 [1,6,0,8,12,9,10,13,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step179940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156859 : Forces 14 118 14 [1,6,0,8,12,9,10,13,4,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171887
  decide +kernel

theorem step156860 : Forces 14 118 14 [1,6,0,8,12,9,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125071 : Forces 14 118 13 [1,6,0,8,12,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156859⟩, True.intro⟩, step156860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125072 : Forces 14 118 13 [1,6,0,8,0,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125073 : Forces 14 118 13 [1,6,0,8,0,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77146 : Forces 14 118 12 [1,6,0,8,0,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125070⟩, True.intro⟩, step125071⟩, True.intro⟩, True.intro⟩, step125072⟩, True.intro⟩, step125073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40262 : Forces 14 118 11 [1,6,0,8,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77142⟩, True.intro⟩, step77143⟩, True.intro⟩, True.intro⟩, step77144⟩, True.intro⟩, step77145⟩, step77146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77147 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step125074 : Forces 14 118 13 [1,6,11,8,0,9,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step125075 : Forces 14 118 13 [1,6,11,8,12,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step125076 : Forces 14 118 13 [1,6,11,8,0,9,12,10,4,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step125077 : Forces 14 118 13 [1,6,11,8,0,9,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step125078 : Forces 14 118 13 [1,6,11,8,0,9,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step77148 : Forces 14 118 12 [1,6,11,8,0,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125075⟩, True.intro⟩, step125076⟩, True.intro⟩, True.intro⟩, step125077⟩, step125078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125079 : Forces 14 118 13 [1,6,0,8,11,9,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step125080 : Forces 14 118 13 [1,6,12,8,11,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step125081 : Forces 14 118 13 [1,6,0,8,11,9,12,10,4,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step125082 : Forces 14 118 13 [1,6,0,8,11,9,0,10,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step156861 : Forces 14 118 14 [1,6,0,8,11,9,0,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step156862 : Forces 14 118 14 [1,6,13,8,11,9,0,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step184388 : Forces 14 118 17 [1,6,0,8,11,9,13,10,4,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184389 : Forces 14 118 17 [1,6,16,8,11,9,13,10,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step184390 : Forces 14 118 17 [1,6,0,8,11,9,13,10,4,16,12,3,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step179943 : Forces 14 118 16 [1,6,0,8,11,9,13,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step184388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171888 : Forces 14 118 15 [1,6,0,8,11,9,13,10,4,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179943
  decide +kernel

theorem step156863 : Forces 14 118 14 [1,6,0,8,11,9,13,10,4,0,12,3,2] [] Required := by
  refine advance 7 9 ?_ step171888
  decide +kernel

theorem step156864 : Forces 14 118 14 [1,6,0,8,11,9,0,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125083 : Forces 14 118 13 [1,6,0,8,11,9,0,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step156861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156863⟩, True.intro⟩, True.intro⟩, step156864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77149 : Forces 14 118 12 [1,6,0,8,11,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125081⟩, True.intro⟩, True.intro⟩, step125082⟩, step125083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125084 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step125085 : Forces 14 118 13 [1,6,12,8,0,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step125086 : Forces 14 118 13 [1,6,0,8,12,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step125087 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,12,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad22d6822394834518828c2),(257,p 0x366ad435691e31482c418820c2)] ?_
  decide +kernel

theorem step156865 : Forces 14 118 14 [1,6,0,8,0,9,11,10,4,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step156866 : Forces 14 118 14 [1,6,13,8,0,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step156867 : Forces 14 118 14 [1,6,0,8,13,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step156868 : Forces 14 118 14 [1,6,0,8,0,9,11,10,4,13,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step125088 : Forces 14 118 13 [1,6,0,8,0,9,11,10,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step156865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156866⟩, True.intro⟩, step156867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77150 : Forces 14 118 12 [1,6,0,8,0,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125085⟩, True.intro⟩, step125086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125087⟩, step125088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77151 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,11,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step77152 : Forces 14 118 12 [1,6,0,8,0,9,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40263 : Forces 14 118 11 [1,6,0,8,0,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77148⟩, True.intro⟩, step77149⟩, True.intro⟩, step77150⟩, True.intro⟩, True.intro⟩, step77151⟩, step77152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40264 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step77153 : Forces 14 118 12 [1,6,0,8,0,9,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step77154 : Forces 14 118 12 [1,6,11,8,0,9,0,0,4,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] ?_
  decide +kernel

theorem step125089 : Forces 14 118 13 [1,6,0,8,11,9,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125090 : Forces 14 118 13 [1,6,12,8,11,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step171889 : Forces 14 118 15 [1,6,0,8,11,9,12,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171890 : Forces 14 118 15 [1,6,14,8,11,9,12,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step184391 : Forces 14 118 17 [1,6,0,8,11,9,12,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184392 : Forces 14 118 17 [1,6,16,8,11,9,12,14,4,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step184393 : Forces 14 118 17 [1,6,0,8,11,9,12,14,4,16,10,3,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step179944 : Forces 14 118 16 [1,6,0,8,11,9,12,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171891 : Forces 14 118 15 [1,6,0,8,11,9,12,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179944
  decide +kernel

theorem step171892 : Forces 14 118 15 [1,6,0,8,11,9,12,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step156869 : Forces 14 118 14 [1,6,0,8,11,9,12,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171891⟩, True.intro⟩, step171892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125091 : Forces 14 118 13 [1,6,0,8,11,9,12,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156869
  decide +kernel

theorem step171893 : Forces 14 118 15 [1,6,0,8,11,9,0,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step171894 : Forces 14 118 15 [1,6,14,8,11,9,0,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step186237 : Forces 14 118 18 [1,6,0,8,11,9,14,12,4,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186238 : Forces 14 118 18 [1,6,17,8,11,9,14,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 23 ?_
  decide +kernel

theorem step186239 : Forces 14 118 18 [1,6,0,8,11,9,14,12,4,17,10,3,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step184394 : Forces 14 118 17 [1,6,0,8,11,9,14,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step186237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179945 : Forces 14 118 16 [1,6,0,8,11,9,14,12,4,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step184394
  decide +kernel

theorem step171895 : Forces 14 118 15 [1,6,0,8,11,9,14,12,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179945
  decide +kernel

theorem step171896 : Forces 14 118 15 [1,6,0,8,11,9,0,12,4,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step156870 : Forces 14 118 14 [1,6,0,8,11,9,0,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171895⟩, True.intro⟩, True.intro⟩, step171896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125092 : Forces 14 118 13 [1,6,0,8,11,9,0,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156870
  decide +kernel

theorem step125093 : Forces 14 118 13 [1,6,0,8,11,9,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77155 : Forces 14 118 12 [1,6,0,8,11,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125091⟩, step125092⟩, True.intro⟩, step125093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125094 : Forces 14 118 13 [1,6,0,8,0,9,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step125095 : Forces 14 118 13 [1,6,12,8,0,9,11,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step125096 : Forces 14 118 13 [1,6,0,8,12,9,11,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171897 : Forces 14 118 15 [1,6,0,8,0,9,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171898 : Forces 14 118 15 [1,6,14,8,0,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step171899 : Forces 14 118 15 [1,6,0,8,14,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step171900 : Forces 14 118 15 [1,6,0,8,0,9,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step156871 : Forces 14 118 14 [1,6,0,8,0,9,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171898⟩, True.intro⟩, step171899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125097 : Forces 14 118 13 [1,6,0,8,0,9,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156871
  decide +kernel

theorem step125098 : Forces 14 118 13 [1,6,0,8,0,9,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step77156 : Forces 14 118 12 [1,6,0,8,0,9,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125095⟩, True.intro⟩, step125096⟩, True.intro⟩, True.intro⟩, step125097⟩, True.intro⟩, step125098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77157 : Forces 14 118 12 [1,6,0,8,0,9,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77158 : Forces 14 118 12 [1,6,0,8,0,9,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40265 : Forces 14 118 11 [1,6,0,8,0,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77154⟩, True.intro⟩, step77155⟩, True.intro⟩, step77156⟩, step77157⟩, True.intro⟩, step77158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21614 : Forces 14 118 10 [1,6,0,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40260⟩, True.intro⟩, step40261⟩, True.intro⟩, step40262⟩, step40263⟩, True.intro⟩, step40264⟩, step40265⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
