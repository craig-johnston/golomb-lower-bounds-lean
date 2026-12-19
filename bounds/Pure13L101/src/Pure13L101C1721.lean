import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43391 : Forces 13 101 9 [1,0,0,0,6,7,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step153383 : Forces 13 101 11 [1,8,0,0,6,7,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step234747 : Forces 13 101 12 [1,8,10,0,6,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234748 : Forces 13 101 12 [1,8,10,11,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step234749 : Forces 13 101 12 [1,8,10,0,6,7,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330200 : Forces 13 101 13 [1,8,10,0,6,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330201 : Forces 13 101 13 [1,8,10,12,6,7,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step330202 : Forces 13 101 13 [1,8,10,0,6,7,12,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step330203 : Forces 13 101 13 [1,8,10,0,6,7,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234750 : Forces 13 101 12 [1,8,10,0,6,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330201⟩, True.intro⟩, True.intro⟩, step330202⟩, True.intro⟩, True.intro⟩, step330203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234751 : Forces 13 101 12 [1,8,10,0,6,7,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153384 : Forces 13 101 11 [1,8,10,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234748⟩, True.intro⟩, True.intro⟩, step234749⟩, step234750⟩, True.intro⟩, step234751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234752 : Forces 13 101 12 [1,8,0,10,6,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234753 : Forces 13 101 12 [1,8,11,10,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step330204 : Forces 13 101 13 [1,8,0,10,6,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330205 : Forces 13 101 13 [1,8,12,10,6,7,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x64c524c9283894184a0a),(953,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330206 : Forces 13 101 13 [1,8,0,10,6,7,11,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330207 : Forces 13 101 13 [1,8,0,10,6,7,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step234754 : Forces 13 101 12 [1,8,0,10,6,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330206⟩, True.intro⟩, step330207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330208 : Forces 13 101 13 [1,8,0,10,6,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330209 : Forces 13 101 13 [1,8,12,10,6,7,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330210 : Forces 13 101 13 [1,8,0,10,6,7,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step330211 : Forces 13 101 13 [1,8,0,10,6,7,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234755 : Forces 13 101 12 [1,8,0,10,6,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330210⟩, True.intro⟩, True.intro⟩, step330211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234756 : Forces 13 101 12 [1,8,0,10,6,7,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153385 : Forces 13 101 11 [1,8,0,10,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234754⟩, step234755⟩, True.intro⟩, step234756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234757 : Forces 13 101 12 [1,8,0,0,6,7,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330212 : Forces 13 101 13 [1,8,11,0,6,7,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330213 : Forces 13 101 13 [1,8,11,12,6,7,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step428685 : Forces 13 101 15 [1,8,11,0,6,7,10,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428686 : Forces 13 101 15 [1,8,11,14,6,7,10,12,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step428687 : Forces 13 101 15 [1,8,11,0,6,7,10,12,4,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step395117 : Forces 13 101 14 [1,8,11,0,6,7,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330214 : Forces 13 101 13 [1,8,11,0,6,7,10,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395117
  decide +kernel

theorem step330215 : Forces 13 101 13 [1,8,11,0,6,7,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234758 : Forces 13 101 12 [1,8,11,0,6,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330214⟩, True.intro⟩, step330215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234759 : Forces 13 101 12 [1,8,0,11,6,7,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step330216 : Forces 13 101 13 [1,8,0,0,6,7,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330217 : Forces 13 101 13 [1,8,12,0,6,7,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330218 : Forces 13 101 13 [1,8,0,12,6,7,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330219 : Forces 13 101 13 [1,8,0,0,6,7,10,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234760 : Forces 13 101 12 [1,8,0,0,6,7,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330217⟩, step330218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234761 : Forces 13 101 12 [1,8,0,0,6,7,10,0,4,11,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step153386 : Forces 13 101 11 [1,8,0,0,6,7,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234758⟩, step234759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234760⟩, True.intro⟩, step234761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234762 : Forces 13 101 12 [1,8,0,0,6,7,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330220 : Forces 13 101 13 [1,8,11,0,6,7,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330221 : Forces 13 101 13 [1,8,11,12,6,7,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step330222 : Forces 13 101 13 [1,8,11,0,6,7,12,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step330223 : Forces 13 101 13 [1,8,11,0,6,7,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step234763 : Forces 13 101 12 [1,8,11,0,6,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330221⟩, True.intro⟩, True.intro⟩, step330222⟩, True.intro⟩, True.intro⟩, step330223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330224 : Forces 13 101 13 [1,8,0,11,6,7,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330225 : Forces 13 101 13 [1,8,12,11,6,7,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330226 : Forces 13 101 13 [1,8,0,11,6,7,12,10,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330227 : Forces 13 101 13 [1,8,0,11,6,7,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234764 : Forces 13 101 12 [1,8,0,11,6,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330226⟩, True.intro⟩, True.intro⟩, step330227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330228 : Forces 13 101 13 [1,8,0,0,6,7,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330229 : Forces 13 101 13 [1,8,12,0,6,7,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330230 : Forces 13 101 13 [1,8,0,12,6,7,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330231 : Forces 13 101 13 [1,8,0,0,6,7,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step234765 : Forces 13 101 12 [1,8,0,0,6,7,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330229⟩, step330230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234766 : Forces 13 101 12 [1,8,0,0,6,7,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153387 : Forces 13 101 11 [1,8,0,0,6,7,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234763⟩, step234764⟩, True.intro⟩, True.intro⟩, step234765⟩, True.intro⟩, True.intro⟩, step234766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153388 : Forces 13 101 11 [1,8,0,0,6,7,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90248 : Forces 13 101 10 [1,8,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153384⟩, step153385⟩, True.intro⟩, True.intro⟩, step153386⟩, step153387⟩, True.intro⟩, step153388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43392 : Forces 13 101 9 [1,8,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90248
  decide +kernel

theorem step90249 : Forces 13 101 10 [1,0,8,0,6,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step234767 : Forces 13 101 12 [1,9,8,0,6,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234768 : Forces 13 101 12 [1,9,8,11,6,7,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step234769 : Forces 13 101 12 [1,9,8,0,6,7,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330232 : Forces 13 101 13 [1,9,8,0,6,7,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330233 : Forces 13 101 13 [1,9,8,12,6,7,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step428688 : Forces 13 101 15 [1,9,8,0,6,7,12,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428689 : Forces 13 101 15 [1,9,8,14,6,7,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428690 : Forces 13 101 15 [1,9,8,0,6,7,12,11,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395118 : Forces 13 101 14 [1,9,8,0,6,7,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330234 : Forces 13 101 13 [1,9,8,0,6,7,12,11,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395118
  decide +kernel

theorem step330235 : Forces 13 101 13 [1,9,8,0,6,7,0,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234770 : Forces 13 101 12 [1,9,8,0,6,7,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330233⟩, True.intro⟩, True.intro⟩, step330234⟩, True.intro⟩, True.intro⟩, step330235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234771 : Forces 13 101 12 [1,9,8,0,6,7,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153389 : Forces 13 101 11 [1,9,8,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234768⟩, True.intro⟩, True.intro⟩, step234769⟩, step234770⟩, True.intro⟩, step234771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90250 : Forces 13 101 10 [1,9,8,0,6,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153389
  decide +kernel

theorem step90251 : Forces 13 101 10 [1,0,8,9,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994c939841ca1ce4162882),(666,p 0x64c5249a641cc1ce5122082)] ?_
  decide +kernel

theorem step153390 : Forces 13 101 11 [1,0,8,0,6,7,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330236 : Forces 13 101 13 [1,10,8,0,6,7,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330237 : Forces 13 101 13 [1,10,8,12,6,7,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step330238 : Forces 13 101 13 [1,10,8,0,6,7,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330239 : Forces 13 101 13 [1,10,8,0,6,7,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234772 : Forces 13 101 12 [1,10,8,0,6,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330238⟩, True.intro⟩, step330239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153391 : Forces 13 101 11 [1,10,8,0,6,7,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234772
  decide +kernel

theorem step153392 : Forces 13 101 11 [1,0,8,10,6,7,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step153393 : Forces 13 101 11 [1,0,8,0,6,7,9,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153394 : Forces 13 101 11 [1,0,8,0,6,7,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90252 : Forces 13 101 10 [1,0,8,0,6,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153391⟩, True.intro⟩, step153392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153393⟩, True.intro⟩, step153394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90253 : Forces 13 101 10 [1,0,8,0,6,7,0,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90254 : Forces 13 101 10 [1,0,8,0,6,7,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step43393 : Forces 13 101 9 [1,0,8,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90250⟩, True.intro⟩, step90251⟩, True.intro⟩, True.intro⟩, step90252⟩, step90253⟩, True.intro⟩, step90254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90255 : Forces 13 101 10 [1,0,0,8,6,7,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step234773 : Forces 13 101 12 [1,9,0,8,6,7,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step234774 : Forces 13 101 12 [1,9,11,8,6,7,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step330240 : Forces 13 101 13 [1,9,0,8,6,7,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330241 : Forces 13 101 13 [1,9,12,8,6,7,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step330242 : Forces 13 101 13 [1,9,0,8,6,7,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330243 : Forces 13 101 13 [1,9,0,8,6,7,11,0,4,12,3,2] [] Required := by
  refine collision 3 6 8 12 21 ?_
  decide +kernel

theorem step234775 : Forces 13 101 12 [1,9,0,8,6,7,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330242⟩, True.intro⟩, step330243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234776 : Forces 13 101 12 [1,9,0,8,6,7,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step234777 : Forces 13 101 12 [1,9,0,8,6,7,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step153395 : Forces 13 101 11 [1,9,0,8,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234775⟩, step234776⟩, True.intro⟩, step234777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90256 : Forces 13 101 10 [1,9,0,8,6,7,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153395
  decide +kernel

theorem step90257 : Forces 13 101 10 [1,0,9,8,6,7,0,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step153396 : Forces 13 101 11 [1,0,0,8,6,7,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330244 : Forces 13 101 13 [1,10,0,8,6,7,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330245 : Forces 13 101 13 [1,10,12,8,6,7,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step330246 : Forces 13 101 13 [1,10,0,8,6,7,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330247 : Forces 13 101 13 [1,10,0,8,6,7,9,0,4,12,3,2] [] Required := by
  refine collision 3 6 8 12 21 ?_
  decide +kernel

theorem step234778 : Forces 13 101 12 [1,10,0,8,6,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330246⟩, True.intro⟩, step330247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153397 : Forces 13 101 11 [1,10,0,8,6,7,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234778
  decide +kernel

theorem step153398 : Forces 13 101 11 [1,0,10,8,6,7,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153399 : Forces 13 101 11 [1,0,0,8,6,7,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step153400 : Forces 13 101 11 [1,0,0,8,6,7,9,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90258 : Forces 13 101 10 [1,0,0,8,6,7,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153397⟩, step153398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153399⟩, True.intro⟩, step153400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90259 : Forces 13 101 10 [1,0,0,8,6,7,0,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90260 : Forces 13 101 10 [1,0,0,8,6,7,0,0,4,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43394 : Forces 13 101 9 [1,0,0,8,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90256⟩, step90257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90258⟩, step90259⟩, True.intro⟩, step90260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90261 : Forces 13 101 10 [1,0,0,0,6,7,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step234779 : Forces 13 101 12 [1,9,0,0,6,7,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234780 : Forces 13 101 12 [1,9,11,0,6,7,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step330248 : Forces 13 101 13 [1,9,0,11,6,7,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330249 : Forces 13 101 13 [1,9,12,11,6,7,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step330250 : Forces 13 101 13 [1,9,0,11,6,7,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step330251 : Forces 13 101 13 [1,9,0,11,6,7,8,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234781 : Forces 13 101 12 [1,9,0,11,6,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330250⟩, True.intro⟩, step330251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234782 : Forces 13 101 12 [1,9,0,0,6,7,8,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234783 : Forces 13 101 12 [1,9,0,0,6,7,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153401 : Forces 13 101 11 [1,9,0,0,6,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234780⟩, step234781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234782⟩, True.intro⟩, step234783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90262 : Forces 13 101 10 [1,9,0,0,6,7,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153401
  decide +kernel

theorem step153402 : Forces 13 101 11 [1,0,9,0,6,7,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330252 : Forces 13 101 13 [1,10,9,0,6,7,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330253 : Forces 13 101 13 [1,10,9,12,6,7,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330254 : Forces 13 101 13 [1,10,9,0,6,7,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step330255 : Forces 13 101 13 [1,10,9,0,6,7,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234784 : Forces 13 101 12 [1,10,9,0,6,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330254⟩, True.intro⟩, step330255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153403 : Forces 13 101 11 [1,10,9,0,6,7,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234784
  decide +kernel

theorem step153404 : Forces 13 101 11 [1,0,9,10,6,7,8,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153405 : Forces 13 101 11 [1,0,9,0,6,7,8,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153406 : Forces 13 101 11 [1,0,9,0,6,7,8,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90263 : Forces 13 101 10 [1,0,9,0,6,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153403⟩, True.intro⟩, step153404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153405⟩, True.intro⟩, step153406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90264 : Forces 13 101 10 [1,0,0,9,6,7,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90265 : Forces 13 101 10 [1,0,0,0,6,7,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90266 : Forces 13 101 10 [1,0,0,0,6,7,8,0,4,9,3,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step43395 : Forces 13 101 9 [1,0,0,0,6,7,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90262⟩, step90263⟩, step90264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90265⟩, True.intro⟩, step90266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90267 : Forces 13 101 10 [1,0,0,0,6,7,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step234785 : Forces 13 101 12 [1,9,0,0,6,7,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step428691 : Forces 13 101 15 [1,9,11,0,6,7,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428692 : Forces 13 101 15 [1,9,11,14,6,7,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428693 : Forces 13 101 15 [1,9,11,0,6,7,14,8,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428694 : Forces 13 101 15 [1,9,11,0,6,7,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step395119 : Forces 13 101 14 [1,9,11,0,6,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428692⟩, True.intro⟩, True.intro⟩, step428693⟩, True.intro⟩, True.intro⟩, step428694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330256 : Forces 13 101 13 [1,9,11,0,6,7,0,8,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395119
  decide +kernel

theorem step234786 : Forces 13 101 12 [1,9,11,0,6,7,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330256
  decide +kernel

theorem step234787 : Forces 13 101 12 [1,9,0,11,6,7,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step234788 : Forces 13 101 12 [1,9,0,0,6,7,11,8,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step234789 : Forces 13 101 12 [1,9,0,0,6,7,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step153407 : Forces 13 101 11 [1,9,0,0,6,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234786⟩, step234787⟩, True.intro⟩, True.intro⟩, step234788⟩, True.intro⟩, True.intro⟩, step234789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90268 : Forces 13 101 10 [1,9,0,0,6,7,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153407
  decide +kernel

theorem step90269 : Forces 13 101 10 [1,0,9,0,6,7,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(889,p 0x19314918a41324e612728d1883162882),(222,p 0x19314918a41324e612728d14830e1882)] ?_
  decide +kernel

theorem step90270 : Forces 13 101 10 [1,0,0,9,6,7,0,8,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90271 : Forces 13 101 10 [1,0,0,0,6,7,9,8,4,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step90272 : Forces 13 101 10 [1,0,0,0,6,7,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43396 : Forces 13 101 9 [1,0,0,0,6,7,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90268⟩, step90269⟩, step90270⟩, True.intro⟩, True.intro⟩, step90271⟩, True.intro⟩, True.intro⟩, step90272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43397 : Forces 13 101 9 [1,0,0,0,6,7,0,0,4,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19379 : Forces 13 101 8 [1,0,0,0,6,7,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43392⟩, step43393⟩, step43394⟩, True.intro⟩, True.intro⟩, step43395⟩, step43396⟩, True.intro⟩, step43397⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
