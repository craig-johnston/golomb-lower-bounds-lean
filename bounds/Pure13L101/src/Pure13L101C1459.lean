import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40569 : Forces 13 101 9 [1,0,0,5,7,0,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step145167 : Forces 13 101 11 [1,8,0,5,7,0,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step145168 : Forces 13 101 11 [1,8,10,5,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step223777 : Forces 13 101 12 [1,8,0,5,7,10,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223778 : Forces 13 101 12 [1,8,11,5,7,10,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386524 : Forces 13 101 14 [1,8,0,5,7,10,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386525 : Forces 13 101 14 [1,8,13,5,7,10,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step386526 : Forces 13 101 14 [1,8,0,5,7,10,11,13,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step386527 : Forces 13 101 14 [1,8,0,5,7,10,11,0,3,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step317183 : Forces 13 101 13 [1,8,0,5,7,10,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386526⟩, True.intro⟩, step386527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223779 : Forces 13 101 12 [1,8,0,5,7,10,11,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317183
  decide +kernel

theorem step223780 : Forces 13 101 12 [1,8,0,5,7,10,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step223781 : Forces 13 101 12 [1,8,0,5,7,10,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145169 : Forces 13 101 11 [1,8,0,5,7,10,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223779⟩, step223780⟩, True.intro⟩, step223781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223782 : Forces 13 101 12 [1,8,0,5,7,0,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223783 : Forces 13 101 12 [1,8,11,5,7,0,10,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step386528 : Forces 13 101 14 [1,8,0,5,7,11,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386529 : Forces 13 101 14 [1,8,13,5,7,11,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step386530 : Forces 13 101 14 [1,8,0,5,7,11,10,13,3,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step423518 : Forces 13 101 15 [1,8,0,5,7,11,10,0,3,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step423519 : Forces 13 101 15 [1,8,14,5,7,11,10,0,3,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step423520 : Forces 13 101 15 [1,8,0,5,7,11,10,14,3,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step386531 : Forces 13 101 14 [1,8,0,5,7,11,10,0,3,13,4,2] [] Required := by
  refine splitGap ?_ step423518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317184 : Forces 13 101 13 [1,8,0,5,7,11,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386530⟩, True.intro⟩, step386531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223784 : Forces 13 101 12 [1,8,0,5,7,11,10,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317184
  decide +kernel

theorem step223785 : Forces 13 101 12 [1,8,0,5,7,0,10,11,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step223786 : Forces 13 101 12 [1,8,0,5,7,0,10,0,3,11,4,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step145170 : Forces 13 101 11 [1,8,0,5,7,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223783⟩, True.intro⟩, True.intro⟩, step223784⟩, True.intro⟩, step223785⟩, True.intro⟩, step223786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145171 : Forces 13 101 11 [1,8,0,5,7,0,0,10,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step145172 : Forces 13 101 11 [1,8,0,5,7,0,0,0,3,10,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x6533c731439882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step84188 : Forces 13 101 10 [1,8,0,5,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145168⟩, True.intro⟩, True.intro⟩, step145169⟩, step145170⟩, step145171⟩, True.intro⟩, step145172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40570 : Forces 13 101 9 [1,8,0,5,7,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84188
  decide +kernel

theorem step40571 : Forces 13 101 9 [1,0,8,5,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step84189 : Forces 13 101 10 [1,0,0,5,7,8,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step223787 : Forces 13 101 12 [1,9,0,5,7,8,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223788 : Forces 13 101 12 [1,9,11,5,7,8,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step386532 : Forces 13 101 14 [1,9,0,5,7,8,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386533 : Forces 13 101 14 [1,9,13,5,7,8,11,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386534 : Forces 13 101 14 [1,9,0,5,7,8,11,13,3,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step386535 : Forces 13 101 14 [1,9,0,5,7,8,11,0,3,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step317185 : Forces 13 101 13 [1,9,0,5,7,8,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386534⟩, True.intro⟩, step386535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223789 : Forces 13 101 12 [1,9,0,5,7,8,11,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317185
  decide +kernel

theorem step223790 : Forces 13 101 12 [1,9,0,5,7,8,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step223791 : Forces 13 101 12 [1,9,0,5,7,8,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145173 : Forces 13 101 11 [1,9,0,5,7,8,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223789⟩, step223790⟩, True.intro⟩, step223791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84190 : Forces 13 101 10 [1,9,0,5,7,8,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145173
  decide +kernel

theorem step84191 : Forces 13 101 10 [1,0,9,5,7,8,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step84192 : Forces 13 101 10 [1,0,0,5,7,8,9,0,3,0,4,2] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step84193 : Forces 13 101 10 [1,0,0,5,7,8,0,9,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step84194 : Forces 13 101 10 [1,0,0,5,7,8,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40572 : Forces 13 101 9 [1,0,0,5,7,8,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84190⟩, step84191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84192⟩, step84193⟩, True.intro⟩, step84194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84195 : Forces 13 101 10 [1,0,0,5,7,0,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step223792 : Forces 13 101 12 [1,9,0,5,7,0,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223793 : Forces 13 101 12 [1,9,11,5,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step386536 : Forces 13 101 14 [1,9,0,5,7,11,8,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386537 : Forces 13 101 14 [1,9,13,5,7,11,8,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step386538 : Forces 13 101 14 [1,9,0,5,7,11,8,13,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step386539 : Forces 13 101 14 [1,9,0,5,7,11,8,0,3,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step317186 : Forces 13 101 13 [1,9,0,5,7,11,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386538⟩, True.intro⟩, step386539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223794 : Forces 13 101 12 [1,9,0,5,7,11,8,0,3,0,4,2] [] Required := by
  refine advance 3 5 ?_ step317186
  decide +kernel

theorem step223795 : Forces 13 101 12 [1,9,0,5,7,0,8,11,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223796 : Forces 13 101 12 [1,9,0,5,7,0,8,0,3,11,4,2] [] Required := by
  refine priced 9999 [(256,p 0x32620e4c831439882c518828c2),(1026,p 0x2a4a0e3c731439882c418820c2),(513,p 0x26420e3c631418c6)] ?_
  decide +kernel

theorem step145174 : Forces 13 101 11 [1,9,0,5,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223793⟩, True.intro⟩, True.intro⟩, step223794⟩, True.intro⟩, step223795⟩, True.intro⟩, step223796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84196 : Forces 13 101 10 [1,9,0,5,7,0,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145174
  decide +kernel

theorem step84197 : Forces 13 101 10 [1,0,9,5,7,0,8,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84198 : Forces 13 101 10 [1,0,0,5,7,9,8,0,3,0,4,2] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step84199 : Forces 13 101 10 [1,0,0,5,7,0,8,9,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 12 ?_
  decide +kernel

theorem step84200 : Forces 13 101 10 [1,0,0,5,7,0,8,0,3,9,4,2] [] Required := by
  refine collision 3 5 8 10 12 ?_
  decide +kernel

theorem step40573 : Forces 13 101 9 [1,0,0,5,7,0,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84196⟩, step84197⟩, True.intro⟩, True.intro⟩, step84198⟩, True.intro⟩, step84199⟩, True.intro⟩, step84200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40574 : Forces 13 101 9 [1,0,0,5,7,0,0,8,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step40575 : Forces 13 101 9 [1,0,0,5,7,0,0,0,3,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step18333 : Forces 13 101 8 [1,0,0,5,7,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40570⟩, step40571⟩, True.intro⟩, True.intro⟩, step40572⟩, step40573⟩, step40574⟩, True.intro⟩, step40575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40576 : Forces 13 101 9 [1,0,0,5,0,7,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step145175 : Forces 13 101 11 [1,8,0,5,0,7,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223797 : Forces 13 101 12 [1,8,10,5,0,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step223798 : Forces 13 101 12 [1,8,10,5,11,7,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step223799 : Forces 13 101 12 [1,8,10,5,0,7,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step317187 : Forces 13 101 13 [1,8,10,5,0,7,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317188 : Forces 13 101 13 [1,8,10,5,12,7,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step317189 : Forces 13 101 13 [1,8,10,5,0,7,12,11,3,0,4,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step317190 : Forces 13 101 13 [1,8,10,5,0,7,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step223800 : Forces 13 101 12 [1,8,10,5,0,7,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317188⟩, True.intro⟩, step317189⟩, True.intro⟩, True.intro⟩, step317190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223801 : Forces 13 101 12 [1,8,10,5,0,7,0,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step145176 : Forces 13 101 11 [1,8,10,5,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223798⟩, True.intro⟩, step223799⟩, step223800⟩, True.intro⟩, step223801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223802 : Forces 13 101 12 [1,8,0,5,10,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223803 : Forces 13 101 12 [1,8,11,5,10,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step317191 : Forces 13 101 13 [1,8,0,5,10,7,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317192 : Forces 13 101 13 [1,8,12,5,10,7,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step317193 : Forces 13 101 13 [1,8,0,5,10,7,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317194 : Forces 13 101 13 [1,8,0,5,10,7,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223804 : Forces 13 101 12 [1,8,0,5,10,7,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317193⟩, True.intro⟩, step317194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223805 : Forces 13 101 12 [1,8,0,5,10,7,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step223806 : Forces 13 101 12 [1,8,0,5,10,7,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145177 : Forces 13 101 11 [1,8,0,5,10,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223804⟩, step223805⟩, True.intro⟩, step223806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223807 : Forces 13 101 12 [1,8,0,5,0,7,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317195 : Forces 13 101 13 [1,8,11,5,0,7,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317196 : Forces 13 101 13 [1,8,11,5,12,7,10,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317197 : Forces 13 101 13 [1,8,11,5,0,7,10,12,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step317198 : Forces 13 101 13 [1,8,11,5,0,7,10,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step223808 : Forces 13 101 12 [1,8,11,5,0,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317196⟩, True.intro⟩, True.intro⟩, step317197⟩, True.intro⟩, step317198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317199 : Forces 13 101 13 [1,8,0,5,11,7,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317200 : Forces 13 101 13 [1,8,12,5,11,7,10,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step317201 : Forces 13 101 13 [1,8,0,5,11,7,10,12,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step317202 : Forces 13 101 13 [1,8,0,5,11,7,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step223809 : Forces 13 101 12 [1,8,0,5,11,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317201⟩, True.intro⟩, step317202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317203 : Forces 13 101 13 [1,8,0,5,0,7,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317204 : Forces 13 101 13 [1,8,12,5,0,7,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step317205 : Forces 13 101 13 [1,8,0,5,12,7,10,11,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step317206 : Forces 13 101 13 [1,8,0,5,0,7,10,11,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step223810 : Forces 13 101 12 [1,8,0,5,0,7,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317204⟩, True.intro⟩, step317205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223811 : Forces 13 101 12 [1,8,0,5,0,7,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145178 : Forces 13 101 11 [1,8,0,5,0,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223808⟩, True.intro⟩, step223809⟩, True.intro⟩, True.intro⟩, step223810⟩, True.intro⟩, step223811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223812 : Forces 13 101 12 [1,8,0,5,0,7,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step317207 : Forces 13 101 13 [1,8,11,5,0,7,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317208 : Forces 13 101 13 [1,8,11,5,12,7,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step317209 : Forces 13 101 13 [1,8,11,5,0,7,12,10,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step317210 : Forces 13 101 13 [1,8,11,5,0,7,0,10,3,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step223813 : Forces 13 101 12 [1,8,11,5,0,7,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317208⟩, True.intro⟩, step317209⟩, True.intro⟩, True.intro⟩, step317210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223814 : Forces 13 101 12 [1,8,0,5,11,7,0,10,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step317211 : Forces 13 101 13 [1,8,0,5,0,7,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317212 : Forces 13 101 13 [1,8,12,5,0,7,11,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step317213 : Forces 13 101 13 [1,8,0,5,12,7,11,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step317214 : Forces 13 101 13 [1,8,0,5,0,7,11,10,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223815 : Forces 13 101 12 [1,8,0,5,0,7,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317212⟩, True.intro⟩, step317213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223816 : Forces 13 101 12 [1,8,0,5,0,7,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145179 : Forces 13 101 11 [1,8,0,5,0,7,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223813⟩, True.intro⟩, step223814⟩, True.intro⟩, step223815⟩, True.intro⟩, True.intro⟩, step223816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145180 : Forces 13 101 11 [1,8,0,5,0,7,0,0,3,10,4,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step84201 : Forces 13 101 10 [1,8,0,5,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145176⟩, True.intro⟩, step145177⟩, True.intro⟩, step145178⟩, step145179⟩, True.intro⟩, step145180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40577 : Forces 13 101 9 [1,8,0,5,0,7,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84201
  decide +kernel

theorem step40578 : Forces 13 101 9 [1,0,8,5,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0x32629265324e61e314818a3162882),(953,p 0x3262924d324e61e314814a3122082)] ?_
  decide +kernel

theorem step84202 : Forces 13 101 10 [1,0,0,5,8,7,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step223817 : Forces 13 101 12 [1,9,0,5,8,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223818 : Forces 13 101 12 [1,9,11,5,8,7,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step317215 : Forces 13 101 13 [1,9,0,5,8,7,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317216 : Forces 13 101 13 [1,9,12,5,8,7,11,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step317217 : Forces 13 101 13 [1,9,0,5,8,7,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317218 : Forces 13 101 13 [1,9,0,5,8,7,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223819 : Forces 13 101 12 [1,9,0,5,8,7,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317217⟩, True.intro⟩, step317218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223820 : Forces 13 101 12 [1,9,0,5,8,7,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step223821 : Forces 13 101 12 [1,9,0,5,8,7,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145181 : Forces 13 101 11 [1,9,0,5,8,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223819⟩, step223820⟩, True.intro⟩, step223821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84203 : Forces 13 101 10 [1,9,0,5,8,7,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145181
  decide +kernel

theorem step84204 : Forces 13 101 10 [1,0,9,5,8,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step84205 : Forces 13 101 10 [1,0,0,5,8,7,9,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84206 : Forces 13 101 10 [1,0,0,5,8,7,0,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step84207 : Forces 13 101 10 [1,0,0,5,8,7,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40579 : Forces 13 101 9 [1,0,0,5,8,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84203⟩, step84204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84205⟩, step84206⟩, True.intro⟩, step84207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40580 : Forces 13 101 9 [1,0,0,5,0,7,8,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step40581 : Forces 13 101 9 [1,0,0,5,0,7,0,8,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a49cc4472906962882),(527,p 0x32629231482649cc3c72906922082),(526,p 0x739c38a1082)] ?_
  decide +kernel

theorem step40582 : Forces 13 101 9 [1,0,0,5,0,7,0,0,3,8,4,2] [] Required := by
  refine priced 10000 [(140,p 0xca649cc3c72906962882),(541,p 0xca649cc3c72905922082),(141,p 0xaa641cc3c62905922082),(461,p 0x9a641cc3c62904922082),(140,p 0x99e39cc3c62904922082),(80,p 0x99e39cc3c629038a1082),(140,p 0x99e39cc34629038a1082)] ?_
  decide +kernel

theorem step18334 : Forces 13 101 8 [1,0,0,5,0,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40577⟩, step40578⟩, True.intro⟩, step40579⟩, True.intro⟩, step40580⟩, step40581⟩, True.intro⟩, step40582⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
