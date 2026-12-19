import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40287 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step40288 : Forces 14 118 11 [1,6,9,10,8,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(76,p 0x6db354932aa6498a1cc40c61863083182),(382,p 0x1b6cd524baa99262873103186),(76,p 0x1b6cd524aa698e62873103186),(229,p 0xdb66a925534c73143188),(153,p 0xdb662925534c73143188),(382,p 0x6d529492699e318a),(76,p 0x6d529492679e318a),(76,p 0x318c)] ?_
  decide +kernel

theorem step77213 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step77214 : Forces 14 118 12 [1,6,9,11,8,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step125169 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125170 : Forces 14 118 13 [1,6,9,12,8,10,11,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step125171 : Forces 14 118 13 [1,6,9,0,8,10,11,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125172 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125173 : Forces 14 118 13 [1,6,9,0,8,10,11,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77215 : Forces 14 118 12 [1,6,9,0,8,10,11,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125171⟩, True.intro⟩, step125172⟩, step125173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77216 : Forces 14 118 12 [1,6,9,0,8,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77217 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77218 : Forces 14 118 12 [1,6,9,0,8,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40289 : Forces 14 118 11 [1,6,9,0,8,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77214⟩, True.intro⟩, True.intro⟩, step77215⟩, step77216⟩, True.intro⟩, step77217⟩, step77218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77219 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step77220 : Forces 14 118 12 [1,6,9,11,8,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xdb66a9254a41c98e62873103186),(834,p 0x36a94a49325071e318a)] ?_
  decide +kernel

theorem step125174 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step125175 : Forces 14 118 13 [1,6,9,12,8,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step125176 : Forces 14 118 13 [1,6,9,0,8,11,10,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125177 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125178 : Forces 14 118 13 [1,6,9,0,8,11,10,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77221 : Forces 14 118 12 [1,6,9,0,8,11,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125176⟩, True.intro⟩, step125177⟩, step125178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77222 : Forces 14 118 12 [1,6,9,0,8,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77223 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77224 : Forces 14 118 12 [1,6,9,0,8,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40290 : Forces 14 118 11 [1,6,9,0,8,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77220⟩, True.intro⟩, step77221⟩, True.intro⟩, step77222⟩, True.intro⟩, step77223⟩, step77224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77225 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step77226 : Forces 14 118 12 [1,6,9,11,8,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step125179 : Forces 14 118 13 [1,6,9,0,8,11,0,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step125180 : Forces 14 118 13 [1,6,9,12,8,11,0,10,4,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa48b520a92730939439c8),(257,p 0x6d529492639cc),(512,p 0x1b54a52439ce)] ?_
  decide +kernel

theorem step156900 : Forces 14 118 14 [1,6,9,0,8,11,12,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156901 : Forces 14 118 14 [1,6,9,13,8,11,12,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step156902 : Forces 14 118 14 [1,6,9,0,8,11,12,10,4,13,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a078c41862083102),(370,p 0xd5ac2108)] ?_
  decide +kernel

theorem step156903 : Forces 14 118 14 [1,6,9,0,8,11,12,10,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125181 : Forces 14 118 13 [1,6,9,0,8,11,12,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156902⟩, step156903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125182 : Forces 14 118 13 [1,6,9,0,8,11,0,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125183 : Forces 14 118 13 [1,6,9,0,8,11,0,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77227 : Forces 14 118 12 [1,6,9,0,8,11,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125180⟩, True.intro⟩, True.intro⟩, step125181⟩, True.intro⟩, True.intro⟩, step125182⟩, step125183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125184 : Forces 14 118 13 [1,6,9,0,8,0,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step125185 : Forces 14 118 13 [1,6,9,12,8,0,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step156904 : Forces 14 118 14 [1,6,9,0,8,12,11,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156905 : Forces 14 118 14 [1,6,9,13,8,12,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step156906 : Forces 14 118 14 [1,6,9,0,8,12,11,10,4,13,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step156907 : Forces 14 118 14 [1,6,9,0,8,12,11,10,4,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125186 : Forces 14 118 13 [1,6,9,0,8,12,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156906⟩, step156907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125187 : Forces 14 118 13 [1,6,9,0,8,0,11,10,4,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step125188 : Forces 14 118 13 [1,6,9,0,8,0,11,10,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77228 : Forces 14 118 12 [1,6,9,0,8,0,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125185⟩, True.intro⟩, step125186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125187⟩, step125188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77229 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step77230 : Forces 14 118 12 [1,6,9,0,8,0,0,10,4,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40291 : Forces 14 118 11 [1,6,9,0,8,0,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77226⟩, True.intro⟩, step77227⟩, step77228⟩, True.intro⟩, True.intro⟩, step77229⟩, step77230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77231 : Forces 14 118 12 [1,6,9,0,8,0,0,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step77232 : Forces 14 118 12 [1,6,9,11,8,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa99062873103186),(2,p 0x366ad45534473143188),(2,p 0x356b2689e318a)] ?_
  decide +kernel

theorem step125189 : Forces 14 118 13 [1,6,9,0,8,11,0,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step125190 : Forces 14 118 13 [1,6,9,12,8,11,0,0,4,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step156908 : Forces 14 118 14 [1,6,9,0,8,11,12,0,4,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156909 : Forces 14 118 14 [1,6,9,13,8,11,12,0,4,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step156910 : Forces 14 118 14 [1,6,9,0,8,11,12,13,4,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step156911 : Forces 14 118 14 [1,6,9,0,8,11,12,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step125191 : Forces 14 118 13 [1,6,9,0,8,11,12,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step156908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156910⟩, True.intro⟩, True.intro⟩, step156911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125192 : Forces 14 118 13 [1,6,9,0,8,11,0,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step125193 : Forces 14 118 13 [1,6,9,0,8,11,0,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step77233 : Forces 14 118 12 [1,6,9,0,8,11,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125190⟩, True.intro⟩, True.intro⟩, step125191⟩, step125192⟩, True.intro⟩, True.intro⟩, step125193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77234 : Forces 14 118 12 [1,6,9,0,8,0,11,0,4,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step77235 : Forces 14 118 12 [1,6,9,0,8,0,0,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step77236 : Forces 14 118 12 [1,6,9,0,8,0,0,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40292 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77232⟩, True.intro⟩, step77233⟩, step77234⟩, step77235⟩, True.intro⟩, True.intro⟩, step77236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40293 : Forces 14 118 11 [1,6,9,0,8,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21620 : Forces 14 118 10 [1,6,9,0,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40288⟩, True.intro⟩, step40289⟩, step40290⟩, step40291⟩, True.intro⟩, step40292⟩, step40293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40294 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step40295 : Forces 14 118 11 [1,6,10,9,8,0,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step40296 : Forces 14 118 11 [1,6,0,9,8,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db354936a92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step77237 : Forces 14 118 12 [1,6,0,9,8,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77238 : Forces 14 118 12 [1,6,11,9,8,0,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step77239 : Forces 14 118 12 [1,6,0,9,8,11,10,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step125194 : Forces 14 118 13 [1,6,0,9,8,0,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125195 : Forces 14 118 13 [1,6,12,9,8,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125196 : Forces 14 118 13 [1,6,0,9,8,12,10,11,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step125197 : Forces 14 118 13 [1,6,0,9,8,0,10,11,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125198 : Forces 14 118 13 [1,6,0,9,8,0,10,11,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77240 : Forces 14 118 12 [1,6,0,9,8,0,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125195⟩, True.intro⟩, True.intro⟩, step125196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125197⟩, step125198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77241 : Forces 14 118 12 [1,6,0,9,8,0,10,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step125199 : Forces 14 118 13 [1,6,0,9,8,0,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125200 : Forces 14 118 13 [1,6,12,9,8,0,10,0,4,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step156912 : Forces 14 118 14 [1,6,0,9,8,12,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156913 : Forces 14 118 14 [1,6,13,9,8,12,10,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156914 : Forces 14 118 14 [1,6,0,9,8,12,10,13,4,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step156915 : Forces 14 118 14 [1,6,0,9,8,12,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125201 : Forces 14 118 13 [1,6,0,9,8,12,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156914⟩, True.intro⟩, step156915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125202 : Forces 14 118 13 [1,6,0,9,8,0,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125203 : Forces 14 118 13 [1,6,0,9,8,0,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77242 : Forces 14 118 12 [1,6,0,9,8,0,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125200⟩, True.intro⟩, True.intro⟩, step125201⟩, True.intro⟩, step125202⟩, True.intro⟩, step125203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40297 : Forces 14 118 11 [1,6,0,9,8,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77238⟩, True.intro⟩, True.intro⟩, step77239⟩, True.intro⟩, step77240⟩, True.intro⟩, step77241⟩, step77242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77243 : Forces 14 118 12 [1,6,0,9,8,0,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step77244 : Forces 14 118 12 [1,6,11,9,8,0,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step77245 : Forces 14 118 12 [1,6,0,9,8,11,0,10,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125204 : Forces 14 118 13 [1,6,0,9,8,0,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step125205 : Forces 14 118 13 [1,6,12,9,8,0,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step125206 : Forces 14 118 13 [1,6,0,9,8,12,11,10,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520528e34618830c2),(357,p 0xdaa529224318818c2),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step125207 : Forces 14 118 13 [1,6,0,9,8,0,11,10,4,12,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step125208 : Forces 14 118 13 [1,6,0,9,8,0,11,10,4,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step77246 : Forces 14 118 12 [1,6,0,9,8,0,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125205⟩, True.intro⟩, True.intro⟩, step125206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125207⟩, step125208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77247 : Forces 14 118 12 [1,6,0,9,8,0,0,10,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x366ad435691ab417548314398834518828c2),(566,p 0x366ad4356916b4154c8314398834518828c2),(188,p 0x366ad4356916b4154c831431882c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step77248 : Forces 14 118 12 [1,6,0,9,8,0,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40298 : Forces 14 118 11 [1,6,0,9,8,0,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77244⟩, True.intro⟩, True.intro⟩, step77245⟩, step77246⟩, True.intro⟩, True.intro⟩, step77247⟩, step77248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40299 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step77249 : Forces 14 118 12 [1,6,0,9,8,0,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step77250 : Forces 14 118 12 [1,6,11,9,8,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step125209 : Forces 14 118 13 [1,6,0,9,8,11,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125210 : Forces 14 118 13 [1,6,12,9,8,11,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step171928 : Forces 14 118 15 [1,6,0,9,8,11,12,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171929 : Forces 14 118 15 [1,6,14,9,8,11,12,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step184401 : Forces 14 118 17 [1,6,0,9,8,11,12,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184402 : Forces 14 118 17 [1,6,16,9,8,11,12,14,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step184403 : Forces 14 118 17 [1,6,0,9,8,11,12,14,4,16,10,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step179956 : Forces 14 118 16 [1,6,0,9,8,11,12,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171930 : Forces 14 118 15 [1,6,0,9,8,11,12,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179956
  decide +kernel

theorem step171931 : Forces 14 118 15 [1,6,0,9,8,11,12,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step156916 : Forces 14 118 14 [1,6,0,9,8,11,12,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171930⟩, True.intro⟩, step171931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125211 : Forces 14 118 13 [1,6,0,9,8,11,12,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156916
  decide +kernel

theorem step125212 : Forces 14 118 13 [1,6,0,9,8,11,0,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step125213 : Forces 14 118 13 [1,6,0,9,8,11,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77251 : Forces 14 118 12 [1,6,0,9,8,11,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125211⟩, step125212⟩, True.intro⟩, step125213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125214 : Forces 14 118 13 [1,6,0,9,8,0,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step125215 : Forces 14 118 13 [1,6,12,9,8,0,11,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(833,p 0x1b35492a4a0e4473143188),(2500,p 0x14a509420318c)] ?_
  decide +kernel

theorem step171932 : Forces 14 118 15 [1,6,0,9,8,12,11,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171933 : Forces 14 118 15 [1,6,14,9,8,12,11,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step171934 : Forces 14 118 15 [1,6,0,9,8,12,11,14,4,0,10,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step171935 : Forces 14 118 15 [1,6,0,9,8,12,11,0,4,14,10,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step156917 : Forces 14 118 14 [1,6,0,9,8,12,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171934⟩, True.intro⟩, step171935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125216 : Forces 14 118 13 [1,6,0,9,8,12,11,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156917
  decide +kernel

theorem step171936 : Forces 14 118 15 [1,6,0,9,8,0,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171937 : Forces 14 118 15 [1,6,14,9,8,0,11,12,4,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step171938 : Forces 14 118 15 [1,6,0,9,8,14,11,12,4,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171939 : Forces 14 118 15 [1,6,0,9,8,0,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step156918 : Forces 14 118 14 [1,6,0,9,8,0,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171937⟩, True.intro⟩, True.intro⟩, step171938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125217 : Forces 14 118 13 [1,6,0,9,8,0,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156918
  decide +kernel

theorem step125218 : Forces 14 118 13 [1,6,0,9,8,0,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step77252 : Forces 14 118 12 [1,6,0,9,8,0,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125215⟩, True.intro⟩, True.intro⟩, step125216⟩, True.intro⟩, step125217⟩, True.intro⟩, step125218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77253 : Forces 14 118 12 [1,6,0,9,8,0,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77254 : Forces 14 118 12 [1,6,0,9,8,0,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40300 : Forces 14 118 11 [1,6,0,9,8,0,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77250⟩, True.intro⟩, True.intro⟩, step77251⟩, step77252⟩, step77253⟩, True.intro⟩, step77254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21621 : Forces 14 118 10 [1,6,0,9,8,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40295⟩, True.intro⟩, True.intro⟩, step40296⟩, step40297⟩, step40298⟩, True.intro⟩, step40299⟩, step40300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40301 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step40302 : Forces 14 118 11 [1,6,10,0,8,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step77255 : Forces 14 118 12 [1,6,0,10,8,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step77256 : Forces 14 118 12 [1,6,11,10,8,9,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77257 : Forces 14 118 12 [1,6,0,10,8,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step77258 : Forces 14 118 12 [1,6,0,10,8,9,0,11,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step77259 : Forces 14 118 12 [1,6,0,10,8,9,0,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125219 : Forces 14 118 13 [1,6,0,10,8,9,0,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125220 : Forces 14 118 13 [1,6,12,10,8,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step156919 : Forces 14 118 14 [1,6,0,10,8,9,12,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156920 : Forces 14 118 14 [1,6,13,10,8,9,12,0,4,0,11,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step156921 : Forces 14 118 14 [1,6,0,10,8,9,12,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156922 : Forces 14 118 14 [1,6,0,10,8,9,12,0,4,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step125221 : Forces 14 118 13 [1,6,0,10,8,9,12,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156921⟩, True.intro⟩, step156922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125222 : Forces 14 118 13 [1,6,0,10,8,9,0,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125223 : Forces 14 118 13 [1,6,0,10,8,9,0,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77260 : Forces 14 118 12 [1,6,0,10,8,9,0,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125221⟩, step125222⟩, True.intro⟩, step125223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40303 : Forces 14 118 11 [1,6,0,10,8,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77257⟩, step77258⟩, True.intro⟩, step77259⟩, step77260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77261 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step77262 : Forces 14 118 12 [1,6,11,0,8,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77263 : Forces 14 118 12 [1,6,0,11,8,9,10,0,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step125224 : Forces 14 118 13 [1,6,0,0,8,9,10,11,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step125225 : Forces 14 118 13 [1,6,12,0,8,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125226 : Forces 14 118 13 [1,6,0,12,8,9,10,11,4,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x6db35491aa40a51c528c3c618830c2),(116,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step125227 : Forces 14 118 13 [1,6,0,0,8,9,10,11,4,12,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125228 : Forces 14 118 13 [1,6,0,0,8,9,10,11,4,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77264 : Forces 14 118 12 [1,6,0,0,8,9,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125225⟩, step125226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125227⟩, step125228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125229 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step125230 : Forces 14 118 13 [1,6,12,0,8,9,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step125231 : Forces 14 118 13 [1,6,0,12,8,9,10,0,4,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step125232 : Forces 14 118 13 [1,6,0,0,8,9,10,12,4,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step125233 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77265 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step125229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125230⟩, step125231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125232⟩, True.intro⟩, True.intro⟩, step125233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125234 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125235 : Forces 14 118 13 [1,6,12,0,8,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step156923 : Forces 14 118 14 [1,6,0,12,8,9,10,0,4,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step156924 : Forces 14 118 14 [1,6,13,12,8,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step156925 : Forces 14 118 14 [1,6,0,12,8,9,10,13,4,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156926 : Forces 14 118 14 [1,6,0,12,8,9,10,0,4,13,11,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step125236 : Forces 14 118 13 [1,6,0,12,8,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step156923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156925⟩, True.intro⟩, step156926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125237 : Forces 14 118 13 [1,6,0,0,8,9,10,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step125238 : Forces 14 118 13 [1,6,0,0,8,9,10,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step77266 : Forces 14 118 12 [1,6,0,0,8,9,10,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step125234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125235⟩, step125236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125237⟩, True.intro⟩, step125238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40304 : Forces 14 118 11 [1,6,0,0,8,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77262⟩, step77263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77264⟩, True.intro⟩, step77265⟩, step77266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77267 : Forces 14 118 12 [1,6,0,0,8,9,0,10,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step77268 : Forces 14 118 12 [1,6,11,0,8,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77269 : Forces 14 118 12 [1,6,0,11,8,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x36d9aa48d520a92730939449c834618830c2),(430,p 0x36d9aa48d520a92730939441c834618830c2),(107,p 0x6d529492639cc2c418820c2),(215,p 0x1ab58739c18c6)] ?_
  decide +kernel

theorem step125239 : Forces 14 118 13 [1,6,0,0,8,9,11,10,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step156927 : Forces 14 118 14 [1,6,12,0,8,9,11,10,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156928 : Forces 14 118 14 [1,6,12,13,8,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step156929 : Forces 14 118 14 [1,6,12,0,8,9,11,10,4,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step156930 : Forces 14 118 14 [1,6,12,0,8,9,11,10,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step125240 : Forces 14 118 13 [1,6,12,0,8,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step156927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156929⟩, step156930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125241 : Forces 14 118 13 [1,6,0,12,8,9,11,10,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125242 : Forces 14 118 13 [1,6,0,0,8,9,11,10,4,12,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step125243 : Forces 14 118 13 [1,6,0,0,8,9,11,10,4,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77270 : Forces 14 118 12 [1,6,0,0,8,9,11,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step125239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125240⟩, step125241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125242⟩, step125243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77271 : Forces 14 118 12 [1,6,0,0,8,9,0,10,4,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77272 : Forces 14 118 12 [1,6,0,0,8,9,0,10,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40305 : Forces 14 118 11 [1,6,0,0,8,9,0,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step77267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77268⟩, step77269⟩, True.intro⟩, True.intro⟩, step77270⟩, True.intro⟩, True.intro⟩, step77271⟩, step77272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77273 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step77274 : Forces 14 118 12 [1,6,11,0,8,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step77275 : Forces 14 118 12 [1,6,0,11,8,9,0,0,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step125244 : Forces 14 118 13 [1,6,0,0,8,9,11,0,4,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step156931 : Forces 14 118 14 [1,6,12,0,8,9,11,0,4,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step156932 : Forces 14 118 14 [1,6,12,13,8,9,11,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step156933 : Forces 14 118 14 [1,6,12,0,8,9,11,13,4,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156934 : Forces 14 118 14 [1,6,12,0,8,9,11,0,4,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step125245 : Forces 14 118 13 [1,6,12,0,8,9,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step156931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156933⟩, True.intro⟩, True.intro⟩, step156934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125246 : Forces 14 118 13 [1,6,0,12,8,9,11,0,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step125247 : Forces 14 118 13 [1,6,0,0,8,9,11,12,4,10,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step125248 : Forces 14 118 13 [1,6,0,0,8,9,11,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step77276 : Forces 14 118 12 [1,6,0,0,8,9,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step125244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125245⟩, step125246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125247⟩, True.intro⟩, True.intro⟩, step125248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77277 : Forces 14 118 12 [1,6,0,0,8,9,0,11,4,10,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step77278 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,10,11,3,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step40306 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step77273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77274⟩, step77275⟩, True.intro⟩, True.intro⟩, step77276⟩, step77277⟩, True.intro⟩, True.intro⟩, step77278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77279 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step77280 : Forces 14 118 12 [1,6,11,0,8,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step125249 : Forces 14 118 13 [1,6,0,11,8,9,0,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125250 : Forces 14 118 13 [1,6,12,11,8,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171940 : Forces 14 118 15 [1,6,0,11,8,9,12,0,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171941 : Forces 14 118 15 [1,6,14,11,8,9,12,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step184404 : Forces 14 118 17 [1,6,0,11,8,9,12,14,4,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184405 : Forces 14 118 17 [1,6,16,11,8,9,12,14,4,0,10,3,2] [] Required := by
  refine collision 2 5 5 8 35 ?_
  decide +kernel

theorem step184406 : Forces 14 118 17 [1,6,0,11,8,9,12,14,4,16,10,3,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step179957 : Forces 14 118 16 [1,6,0,11,8,9,12,14,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step184404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171942 : Forces 14 118 15 [1,6,0,11,8,9,12,14,4,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179957
  decide +kernel

theorem step171943 : Forces 14 118 15 [1,6,0,11,8,9,12,0,4,14,10,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step156935 : Forces 14 118 14 [1,6,0,11,8,9,12,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171942⟩, True.intro⟩, step171943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125251 : Forces 14 118 13 [1,6,0,11,8,9,12,0,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156935
  decide +kernel

theorem step125252 : Forces 14 118 13 [1,6,0,11,8,9,0,12,4,0,10,3,2] [] Required := by
  refine priced 9999 [(385,p 0xd9aa48d520a92730939439c834618830c2),(384,p 0xd9aa48d520a92730939439c834518828c2),(1539,p 0x739c18c6)] ?_
  decide +kernel

theorem step125253 : Forces 14 118 13 [1,6,0,11,8,9,0,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step77281 : Forces 14 118 12 [1,6,0,11,8,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125251⟩, step125252⟩, True.intro⟩, step125253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125254 : Forces 14 118 13 [1,6,0,0,8,9,11,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step125255 : Forces 14 118 13 [1,6,12,0,8,9,11,0,4,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step125256 : Forces 14 118 13 [1,6,0,12,8,9,11,0,4,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171944 : Forces 14 118 15 [1,6,0,0,8,9,11,12,4,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step171945 : Forces 14 118 15 [1,6,14,0,8,9,11,12,4,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step171946 : Forces 14 118 15 [1,6,0,14,8,9,11,12,4,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171947 : Forces 14 118 15 [1,6,0,0,8,9,11,12,4,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step156936 : Forces 14 118 14 [1,6,0,0,8,9,11,12,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step171944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171945⟩, step171946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125257 : Forces 14 118 13 [1,6,0,0,8,9,11,12,4,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156936
  decide +kernel

theorem step125258 : Forces 14 118 13 [1,6,0,0,8,9,11,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step77282 : Forces 14 118 12 [1,6,0,0,8,9,11,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step125254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125255⟩, step125256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125257⟩, True.intro⟩, step125258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77283 : Forces 14 118 12 [1,6,0,0,8,9,0,11,4,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step77284 : Forces 14 118 12 [1,6,0,0,8,9,0,0,4,11,10,3,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step40307 : Forces 14 118 11 [1,6,0,0,8,9,0,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step77279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77280⟩, step77281⟩, True.intro⟩, True.intro⟩, step77282⟩, step77283⟩, True.intro⟩, step77284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21622 : Forces 14 118 10 [1,6,0,0,8,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40302⟩, step40303⟩, True.intro⟩, True.intro⟩, step40304⟩, step40305⟩, True.intro⟩, step40306⟩, step40307⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
