import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18142 : Forces 14 118 10 [1,7,0,0,3,0,0,5,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step34142 : Forces 14 118 11 [1,7,9,0,3,0,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step34143 : Forces 14 118 11 [1,7,9,10,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step65212 : Forces 14 118 12 [1,7,9,0,3,10,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step65213 : Forces 14 118 12 [1,7,9,11,3,10,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step65214 : Forces 14 118 12 [1,7,9,0,3,10,11,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step65215 : Forces 14 118 12 [1,7,9,0,3,10,0,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step112148 : Forces 14 118 13 [1,7,9,0,3,10,0,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112149 : Forces 14 118 13 [1,7,9,12,3,10,0,5,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112150 : Forces 14 118 13 [1,7,9,0,3,10,12,5,0,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112151 : Forces 14 118 13 [1,7,9,0,3,10,0,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112152 : Forces 14 118 13 [1,7,9,0,3,10,0,5,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65216 : Forces 14 118 12 [1,7,9,0,3,10,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112149⟩, True.intro⟩, True.intro⟩, step112150⟩, True.intro⟩, step112151⟩, True.intro⟩, step112152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65217 : Forces 14 118 12 [1,7,9,0,3,10,0,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34144 : Forces 14 118 11 [1,7,9,0,3,10,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65213⟩, True.intro⟩, True.intro⟩, step65214⟩, True.intro⟩, step65215⟩, step65216⟩, step65217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65218 : Forces 14 118 12 [1,7,9,0,3,0,10,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65219 : Forces 14 118 12 [1,7,9,11,3,0,10,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65220 : Forces 14 118 12 [1,7,9,0,3,11,10,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(75,p 0x36db66a50292714930a49488e41862083102),(301,p 0x36dae5250292712930949478c41852082902),(902,p 0x36daa525025271a2906),(527,p 0x6d55494a02908)] ?_
  decide +kernel

theorem step65221 : Forces 14 118 12 [1,7,9,0,3,0,10,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step112153 : Forces 14 118 13 [1,7,9,0,3,0,10,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112154 : Forces 14 118 13 [1,7,9,12,3,0,10,5,0,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step112155 : Forces 14 118 13 [1,7,9,0,3,12,10,5,0,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step112156 : Forces 14 118 13 [1,7,9,0,3,0,10,5,12,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112157 : Forces 14 118 13 [1,7,9,0,3,0,10,5,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65222 : Forces 14 118 12 [1,7,9,0,3,0,10,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112154⟩, True.intro⟩, step112155⟩, True.intro⟩, True.intro⟩, step112156⟩, True.intro⟩, step112157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65223 : Forces 14 118 12 [1,7,9,0,3,0,10,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34145 : Forces 14 118 11 [1,7,9,0,3,0,10,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65219⟩, True.intro⟩, step65220⟩, True.intro⟩, True.intro⟩, step65221⟩, step65222⟩, step65223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34146 : Forces 14 118 11 [1,7,9,0,3,0,0,5,10,0,0,4,2] [] Required := by
  refine priced 10001 [(213,p 0x6db354918a4154c931478c41852082902),(425,p 0x6db354916a4154c931478c41852082902),(213,p 0x6db354916a4154c931468c41852082902),(426,p 0xd94a5113463142908)] ?_
  decide +kernel

theorem step65224 : Forces 14 118 12 [1,7,9,0,3,0,0,5,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65225 : Forces 14 118 12 [1,7,9,11,3,0,0,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step112158 : Forces 14 118 13 [1,7,9,0,3,11,0,5,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112159 : Forces 14 118 13 [1,7,9,12,3,11,0,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112160 : Forces 14 118 13 [1,7,9,0,3,11,12,5,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step112161 : Forces 14 118 13 [1,7,9,0,3,11,0,5,12,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step112162 : Forces 14 118 13 [1,7,9,0,3,11,0,5,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step65226 : Forces 14 118 12 [1,7,9,0,3,11,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112159⟩, True.intro⟩, True.intro⟩, step112160⟩, True.intro⟩, step112161⟩, True.intro⟩, step112162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65227 : Forces 14 118 12 [1,7,9,0,3,0,11,5,0,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step65228 : Forces 14 118 12 [1,7,9,0,3,0,0,5,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step65229 : Forces 14 118 12 [1,7,9,0,3,0,0,5,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34147 : Forces 14 118 11 [1,7,9,0,3,0,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65225⟩, True.intro⟩, step65226⟩, step65227⟩, True.intro⟩, step65228⟩, True.intro⟩, step65229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34148 : Forces 14 118 11 [1,7,9,0,3,0,0,5,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18143 : Forces 14 118 10 [1,7,9,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34143⟩, True.intro⟩, step34144⟩, step34145⟩, True.intro⟩, step34146⟩, step34147⟩, step34148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18144 : Forces 14 118 10 [1,7,0,9,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6d9694154c8314418834518828c2),(344,p 0xdb6b94941344731431882c518828c2),(345,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step34149 : Forces 14 118 11 [1,7,0,0,3,9,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step65230 : Forces 14 118 12 [1,7,10,0,3,9,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step65231 : Forces 14 118 12 [1,7,10,11,3,9,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step65232 : Forces 14 118 12 [1,7,10,0,3,9,11,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(75,p 0x36db66a50292714930a49488e41862083102),(301,p 0x36dae5250292712930949478c41852082902),(902,p 0x36daa525025271a2906),(527,p 0x6d55494a02908)] ?_
  decide +kernel

theorem step65233 : Forces 14 118 12 [1,7,10,0,3,9,0,5,11,0,0,4,2] [] Required := by
  refine priced 10004 [(345,p 0x36d9aa48d520a94730a39488c41862083102),(345,p 0x36d9aa48d520a92730939488c41862083102),(344,p 0x3652944473982108),(690,p 0x5ad6)] ?_
  decide +kernel

theorem step150001 : Forces 14 118 14 [1,7,10,0,3,9,0,5,0,11,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step150002 : Forces 14 118 14 [1,7,10,13,3,9,0,5,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150003 : Forces 14 118 14 [1,7,10,0,3,9,13,5,0,11,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step150004 : Forces 14 118 14 [1,7,10,0,3,9,0,5,13,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step150005 : Forces 14 118 14 [1,7,10,0,3,9,0,5,0,11,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112163 : Forces 14 118 13 [1,7,10,0,3,9,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step150001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150002⟩, True.intro⟩, True.intro⟩, step150003⟩, True.intro⟩, step150004⟩, True.intro⟩, step150005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65234 : Forces 14 118 12 [1,7,10,0,3,9,0,5,0,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step112163
  decide +kernel

theorem step65235 : Forces 14 118 12 [1,7,10,0,3,9,0,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34150 : Forces 14 118 11 [1,7,10,0,3,9,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65231⟩, True.intro⟩, True.intro⟩, step65232⟩, True.intro⟩, step65233⟩, step65234⟩, step65235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34151 : Forces 14 118 11 [1,7,0,10,3,9,0,5,0,0,0,4,2] [] Required := by
  refine priced 23 [(1,p 0x6db6cb4a0a92730939441c83c618830c2),(1,p 0x6db6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34152 : Forces 14 118 11 [1,7,0,0,3,9,10,5,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34153 : Forces 14 118 11 [1,7,0,0,3,9,0,5,10,0,0,4,2] [] Required := by
  refine priced 10002 [(118,p 0x6db35491aa41728e614729134618830c2),(411,p 0x6db35491aa41524e612729134618830c2),(118,p 0x6db35491aa41524e612728f34618830c2),(59,p 0x6db35491aa41524e612728d34518828c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34154 : Forces 14 118 11 [1,7,0,0,3,9,0,5,0,10,0,4,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a8d9a941524e612729134618830c2),(527,p 0x6cd5a8a94941320e610728d2c318818c2),(526,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step34155 : Forces 14 118 11 [1,7,0,0,3,9,0,5,0,0,10,4,2] [] Required := by
  refine priced 125 [(7,p 0x36d9a941524e612729134618830c2),(1,p 0x36a94941120e610728d2c318818c2),(1,p 0x36a92941120e60e728b1c318818c2),(10,p 0x174c94a088e730b1c318818c2),(3,p 0xa52818c6)] ?_
  decide +kernel

theorem step18145 : Forces 14 118 10 [1,7,0,0,3,9,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34150⟩, step34151⟩, True.intro⟩, True.intro⟩, step34152⟩, True.intro⟩, step34153⟩, step34154⟩, step34155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34156 : Forces 14 118 11 [1,7,0,0,3,0,9,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65236 : Forces 14 118 12 [1,7,10,0,3,0,9,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65237 : Forces 14 118 12 [1,7,10,11,3,0,9,5,0,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step65238 : Forces 14 118 12 [1,7,10,0,3,11,9,5,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step112164 : Forces 14 118 13 [1,7,10,0,3,0,9,5,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112165 : Forces 14 118 13 [1,7,10,12,3,0,9,5,11,0,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step112166 : Forces 14 118 13 [1,7,10,0,3,12,9,5,11,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step112167 : Forces 14 118 13 [1,7,10,0,3,0,9,5,11,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112168 : Forces 14 118 13 [1,7,10,0,3,0,9,5,11,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65239 : Forces 14 118 12 [1,7,10,0,3,0,9,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step112164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112165⟩, True.intro⟩, step112166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112167⟩, step112168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112169 : Forces 14 118 13 [1,7,10,0,3,0,9,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112170 : Forces 14 118 13 [1,7,10,12,3,0,9,5,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112171 : Forces 14 118 13 [1,7,10,0,3,12,9,5,0,11,0,4,2] [] Required := by
  refine priced 10002 [(476,p 0x1b356a365250292712930949478c41852082902),(953,p 0x1b356a2a525025271a2906)] ?_
  decide +kernel

theorem step112172 : Forces 14 118 13 [1,7,10,0,3,0,9,5,12,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step112173 : Forces 14 118 13 [1,7,10,0,3,0,9,5,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65240 : Forces 14 118 12 [1,7,10,0,3,0,9,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112170⟩, True.intro⟩, step112171⟩, True.intro⟩, True.intro⟩, step112172⟩, True.intro⟩, step112173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65241 : Forces 14 118 12 [1,7,10,0,3,0,9,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34157 : Forces 14 118 11 [1,7,10,0,3,0,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65237⟩, True.intro⟩, step65238⟩, True.intro⟩, True.intro⟩, step65239⟩, step65240⟩, step65241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34158 : Forces 14 118 11 [1,7,0,10,3,0,9,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6db6cb4a0524e4c9314418834518828c2),(513,p 0x6db6cb4a0524e4c8314398834518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step34159 : Forces 14 118 11 [1,7,0,0,3,10,9,5,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34160 : Forces 14 118 11 [1,7,0,0,3,0,9,5,10,0,0,4,2] [] Required := by
  refine priced 49 [(1,p 0x6db354918a40a51c992629134518828c2),(2,p 0x6db354918a40a51c992628f34518828c2),(1,p 0x6db354916a40a51c992628f34518828c2),(2,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step65242 : Forces 14 118 12 [1,7,0,0,3,0,9,5,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step112174 : Forces 14 118 13 [1,7,11,0,3,0,9,5,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112175 : Forces 14 118 13 [1,7,11,12,3,0,9,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112176 : Forces 14 118 13 [1,7,11,0,3,12,9,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(476,p 0x1b356a365250292712930949478c41852082902),(953,p 0x1b356a2a525025271a2906)] ?_
  decide +kernel

theorem step112177 : Forces 14 118 13 [1,7,11,0,3,0,9,5,12,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112178 : Forces 14 118 13 [1,7,11,0,3,0,9,5,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65243 : Forces 14 118 12 [1,7,11,0,3,0,9,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112175⟩, True.intro⟩, step112176⟩, True.intro⟩, True.intro⟩, step112177⟩, True.intro⟩, step112178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65244 : Forces 14 118 12 [1,7,0,11,3,0,9,5,0,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step65245 : Forces 14 118 12 [1,7,0,0,3,11,9,5,0,10,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step65246 : Forces 14 118 12 [1,7,0,0,3,0,9,5,11,10,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step112179 : Forces 14 118 13 [1,7,0,0,3,0,9,5,0,10,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150006 : Forces 14 118 14 [1,7,12,0,3,0,9,5,0,10,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step150007 : Forces 14 118 14 [1,7,12,13,3,0,9,5,0,10,11,4,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step150008 : Forces 14 118 14 [1,7,12,0,3,13,9,5,0,10,11,4,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step150009 : Forces 14 118 14 [1,7,12,0,3,0,9,5,13,10,11,4,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step112180 : Forces 14 118 13 [1,7,12,0,3,0,9,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step150006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150007⟩, True.intro⟩, step150008⟩, True.intro⟩, True.intro⟩, step150009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112181 : Forces 14 118 13 [1,7,0,12,3,0,9,5,0,10,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step112182 : Forces 14 118 13 [1,7,0,0,3,12,9,5,0,10,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112183 : Forces 14 118 13 [1,7,0,0,3,0,9,5,12,10,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65247 : Forces 14 118 12 [1,7,0,0,3,0,9,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step112179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112180⟩, step112181⟩, True.intro⟩, step112182⟩, True.intro⟩, True.intro⟩, step112183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34161 : Forces 14 118 11 [1,7,0,0,3,0,9,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65243⟩, step65244⟩, True.intro⟩, step65245⟩, True.intro⟩, True.intro⟩, step65246⟩, True.intro⟩, step65247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34162 : Forces 14 118 11 [1,7,0,0,3,0,9,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step18146 : Forces 14 118 10 [1,7,0,0,3,0,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34157⟩, step34158⟩, True.intro⟩, step34159⟩, True.intro⟩, True.intro⟩, step34160⟩, step34161⟩, step34162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18147 : Forces 14 118 10 [1,7,0,0,3,0,0,5,9,0,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0xdb66a9235482a99262913c618830c2),(463,p 0xdb66a9235482a992628f34518828c2),(370,p 0x1b294a2268c628b1c318818c2),(556,p 0x739c18c6)] ?_
  decide +kernel

theorem step34163 : Forces 14 118 11 [1,7,0,0,3,0,0,5,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step65248 : Forces 14 118 12 [1,7,10,0,3,0,0,5,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65249 : Forces 14 118 12 [1,7,10,11,3,0,0,5,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step112184 : Forces 14 118 13 [1,7,10,0,3,11,0,5,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112185 : Forces 14 118 13 [1,7,10,12,3,11,0,5,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112186 : Forces 14 118 13 [1,7,10,0,3,11,12,5,0,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step112187 : Forces 14 118 13 [1,7,10,0,3,11,0,5,12,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step112188 : Forces 14 118 13 [1,7,10,0,3,11,0,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65250 : Forces 14 118 12 [1,7,10,0,3,11,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112185⟩, True.intro⟩, True.intro⟩, step112186⟩, True.intro⟩, step112187⟩, True.intro⟩, step112188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112189 : Forces 14 118 13 [1,7,10,0,3,0,11,5,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112190 : Forces 14 118 13 [1,7,10,12,3,0,11,5,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step150010 : Forces 14 118 14 [1,7,10,0,3,12,11,5,0,9,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150011 : Forces 14 118 14 [1,7,10,13,3,12,11,5,0,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step150012 : Forces 14 118 14 [1,7,10,0,3,12,11,5,13,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step150013 : Forces 14 118 14 [1,7,10,0,3,12,11,5,0,9,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112191 : Forces 14 118 13 [1,7,10,0,3,12,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step150010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150012⟩, True.intro⟩, step150013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112192 : Forces 14 118 13 [1,7,10,0,3,0,11,5,12,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step112193 : Forces 14 118 13 [1,7,10,0,3,0,11,5,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step65251 : Forces 14 118 12 [1,7,10,0,3,0,11,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112190⟩, True.intro⟩, step112191⟩, True.intro⟩, True.intro⟩, step112192⟩, True.intro⟩, step112193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65252 : Forces 14 118 12 [1,7,10,0,3,0,0,5,11,9,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step65253 : Forces 14 118 12 [1,7,10,0,3,0,0,5,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34164 : Forces 14 118 11 [1,7,10,0,3,0,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step65248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65249⟩, True.intro⟩, step65250⟩, step65251⟩, True.intro⟩, step65252⟩, True.intro⟩, step65253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34165 : Forces 14 118 11 [1,7,0,10,3,0,0,5,0,9,0,4,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step65254 : Forces 14 118 12 [1,7,0,0,3,10,0,5,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112194 : Forces 14 118 13 [1,7,11,0,3,10,0,5,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112195 : Forces 14 118 13 [1,7,11,12,3,10,0,5,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112196 : Forces 14 118 13 [1,7,11,0,3,10,12,5,0,9,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(278,p 0x6cd5a8a94940949c68a41842082102),(555,p 0x1b356a2a525025271a2906),(278,p 0x1b356a2a525025271a2106)] ?_
  decide +kernel

theorem step112197 : Forces 14 118 13 [1,7,11,0,3,10,0,5,12,9,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step112198 : Forces 14 118 13 [1,7,11,0,3,10,0,5,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65255 : Forces 14 118 12 [1,7,11,0,3,10,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112195⟩, True.intro⟩, True.intro⟩, step112196⟩, True.intro⟩, step112197⟩, True.intro⟩, step112198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65256 : Forces 14 118 12 [1,7,0,11,3,10,0,5,0,9,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad46cb4a0a92730839441c834618830c2),(454,p 0x366ad46cb4a0a92730839439c834518828c2),(455,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step65257 : Forces 14 118 12 [1,7,0,0,3,10,11,5,0,9,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step65258 : Forces 14 118 12 [1,7,0,0,3,10,0,5,11,9,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab41728e614728f34518828c2),(465,p 0x366ad4356916b41524e610728f34518828c2),(232,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step65259 : Forces 14 118 12 [1,7,0,0,3,10,0,5,0,9,11,4,2] [] Required := by
  refine priced 10004 [(556,p 0xd9a941524e612729134618830c2),(370,p 0xa94941120e610728d2c318818c2),(185,p 0xa94941120e610728b1c318818c2)] ?_
  decide +kernel

theorem step34166 : Forces 14 118 11 [1,7,0,0,3,10,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step65254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65255⟩, step65256⟩, True.intro⟩, True.intro⟩, step65257⟩, True.intro⟩, step65258⟩, True.intro⟩, step65259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65260 : Forces 14 118 12 [1,7,0,0,3,0,10,5,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step112199 : Forces 14 118 13 [1,7,11,0,3,0,10,5,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112200 : Forces 14 118 13 [1,7,11,12,3,0,10,5,0,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step112201 : Forces 14 118 13 [1,7,11,0,3,12,10,5,0,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step112202 : Forces 14 118 13 [1,7,11,0,3,0,10,5,12,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112203 : Forces 14 118 13 [1,7,11,0,3,0,10,5,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step65261 : Forces 14 118 12 [1,7,11,0,3,0,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step112199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112200⟩, True.intro⟩, step112201⟩, True.intro⟩, True.intro⟩, step112202⟩, True.intro⟩, step112203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65262 : Forces 14 118 12 [1,7,0,11,3,0,10,5,0,9,0,4,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step65263 : Forces 14 118 12 [1,7,0,0,3,11,10,5,0,9,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step65264 : Forces 14 118 12 [1,7,0,0,3,0,10,5,11,9,0,4,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step65265 : Forces 14 118 12 [1,7,0,0,3,0,10,5,0,9,11,4,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step34167 : Forces 14 118 11 [1,7,0,0,3,0,10,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step65260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65261⟩, step65262⟩, True.intro⟩, step65263⟩, True.intro⟩, True.intro⟩, step65264⟩, True.intro⟩, step65265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34168 : Forces 14 118 11 [1,7,0,0,3,0,0,5,10,9,0,4,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step34169 : Forces 14 118 11 [1,7,0,0,3,0,0,5,0,9,10,4,2] [] Required := by
  refine priced 9998 [(496,p 0x1b31282a890629134518828c2),(142,p 0x17292826890628f2c518828c2),(71,p 0x15292822890628d2c318818c2),(1135,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step18148 : Forces 14 118 10 [1,7,0,0,3,0,0,5,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step34163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34164⟩, step34165⟩, True.intro⟩, step34166⟩, step34167⟩, True.intro⟩, step34168⟩, True.intro⟩, step34169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34170 : Forces 14 118 11 [1,7,0,0,3,0,0,5,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step34171 : Forces 14 118 11 [1,7,10,0,3,0,0,5,0,0,9,4,2] [] Required := by
  refine priced 9999 [(588,p 0x36b94941344831468a41852082902),(1177,p 0x2ea9294113463142908),(588,p 0x2e99294113463142908),(588,p 0x2a99294113463142108),(588,p 0xa9294913463142108)] ?_
  decide +kernel

theorem step34172 : Forces 14 118 11 [1,7,0,10,3,0,0,5,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step34173 : Forces 14 118 11 [1,7,0,0,3,10,0,5,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step34174 : Forces 14 118 11 [1,7,0,0,3,0,10,5,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step34175 : Forces 14 118 11 [1,7,0,0,3,0,0,5,10,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step34176 : Forces 14 118 11 [1,7,0,0,3,0,0,5,0,10,9,4,2] [] Required := by
  refine priced 9998 [(496,p 0x1b31282a890629134518828c2),(142,p 0x17292826890628f2c518828c2),(71,p 0x15292822890628d2c318818c2),(1135,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step18149 : Forces 14 118 10 [1,7,0,0,3,0,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step34170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34171⟩, step34172⟩, True.intro⟩, step34173⟩, step34174⟩, True.intro⟩, step34175⟩, step34176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8961 : Forces 14 118 9 [1,7,0,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18143⟩, step18144⟩, True.intro⟩, step18145⟩, step18146⟩, True.intro⟩, step18147⟩, step18148⟩, step18149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3734 : Forces 14 118 8 [1,7,0,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step8961
  decide +kernel

end Pure14L118
