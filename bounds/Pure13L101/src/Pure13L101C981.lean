import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33606 : Forces 13 101 9 [1,3,0,0,7,0,0,0,6,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33607 : Forces 13 101 9 [1,3,8,0,7,0,0,0,6,5,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step72371 : Forces 13 101 10 [1,3,0,8,7,0,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step72372 : Forces 13 101 10 [1,3,9,8,7,0,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step131160 : Forces 13 101 11 [1,3,0,8,7,9,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131161 : Forces 13 101 11 [1,3,10,8,7,9,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step296834 : Forces 13 101 13 [1,3,0,8,7,9,10,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296835 : Forces 13 101 13 [1,3,12,8,7,9,10,0,6,5,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step296836 : Forces 13 101 13 [1,3,0,8,7,9,10,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step296837 : Forces 13 101 13 [1,3,0,8,7,9,10,0,6,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205977 : Forces 13 101 12 [1,3,0,8,7,9,10,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296836⟩, True.intro⟩, True.intro⟩, step296837⟩, True.intro⟩
  decide +kernel

theorem step131162 : Forces 13 101 11 [1,3,0,8,7,9,10,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205977
  decide +kernel

theorem step131163 : Forces 13 101 11 [1,3,0,8,7,9,0,10,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131164 : Forces 13 101 11 [1,3,0,8,7,9,0,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72373 : Forces 13 101 10 [1,3,0,8,7,9,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131162⟩, step131163⟩, True.intro⟩, True.intro⟩, step131164⟩, True.intro⟩
  decide +kernel

theorem step131165 : Forces 13 101 11 [1,3,0,8,7,0,9,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131166 : Forces 13 101 11 [1,3,10,8,7,0,9,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step296838 : Forces 13 101 13 [1,3,0,8,7,10,9,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296839 : Forces 13 101 13 [1,3,12,8,7,10,9,0,6,5,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step296840 : Forces 13 101 13 [1,3,0,8,7,10,9,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step296841 : Forces 13 101 13 [1,3,0,8,7,10,9,0,6,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205978 : Forces 13 101 12 [1,3,0,8,7,10,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296840⟩, True.intro⟩, True.intro⟩, step296841⟩, True.intro⟩
  decide +kernel

theorem step131167 : Forces 13 101 11 [1,3,0,8,7,10,9,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205978
  decide +kernel

theorem step131168 : Forces 13 101 11 [1,3,0,8,7,0,9,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step131169 : Forces 13 101 11 [1,3,0,8,7,0,9,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72374 : Forces 13 101 10 [1,3,0,8,7,0,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131166⟩, True.intro⟩, True.intro⟩, step131167⟩, True.intro⟩, step131168⟩, True.intro⟩, True.intro⟩, step131169⟩, True.intro⟩
  decide +kernel

theorem step72375 : Forces 13 101 10 [1,3,0,8,7,0,0,9,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step72376 : Forces 13 101 10 [1,3,0,8,7,0,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33608 : Forces 13 101 9 [1,3,0,8,7,0,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72372⟩, True.intro⟩, True.intro⟩, step72373⟩, step72374⟩, step72375⟩, True.intro⟩, True.intro⟩, step72376⟩, True.intro⟩
  decide +kernel

theorem step72377 : Forces 13 101 10 [1,3,0,0,7,8,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step131170 : Forces 13 101 11 [1,3,9,0,7,8,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839478a41852082902),(1,p 0x3262d4316926990730739468841842082102),(1,p 0xc98b5134473982908)] ?_
  decide +kernel

theorem step131171 : Forces 13 101 11 [1,3,9,10,7,8,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step416538 : Forces 13 101 15 [1,3,9,0,7,8,10,0,6,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416539 : Forces 13 101 15 [1,3,9,14,7,8,10,0,6,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416540 : Forces 13 101 15 [1,3,9,0,7,8,10,14,6,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416541 : Forces 13 101 15 [1,3,9,0,7,8,10,0,6,5,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step374094 : Forces 13 101 14 [1,3,9,0,7,8,10,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step416538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416540⟩, True.intro⟩, True.intro⟩, step416541⟩, True.intro⟩
  decide +kernel

theorem step296842 : Forces 13 101 13 [1,3,9,0,7,8,10,0,6,5,0,2] [] Required := by
  refine advance 0 3 ?_ step374094
  decide +kernel

theorem step205979 : Forces 13 101 12 [1,3,9,0,7,8,10,0,6,5,0,2] [] Required := by
  refine advance 1 3 ?_ step296842
  decide +kernel

theorem step131172 : Forces 13 101 11 [1,3,9,0,7,8,10,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205979
  decide +kernel

theorem step131173 : Forces 13 101 11 [1,3,9,0,7,8,0,10,6,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0a92730839468c41852082902),(834,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step131174 : Forces 13 101 11 [1,3,9,0,7,8,0,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72378 : Forces 13 101 10 [1,3,9,0,7,8,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131171⟩, True.intro⟩, True.intro⟩, step131172⟩, step131173⟩, True.intro⟩, True.intro⟩, step131174⟩, True.intro⟩
  decide +kernel

theorem step131175 : Forces 13 101 11 [1,3,0,9,7,8,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131176 : Forces 13 101 11 [1,3,10,9,7,8,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step296843 : Forces 13 101 13 [1,3,0,9,7,8,10,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296844 : Forces 13 101 13 [1,3,12,9,7,8,10,0,6,5,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step296845 : Forces 13 101 13 [1,3,0,9,7,8,10,12,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step296846 : Forces 13 101 13 [1,3,0,9,7,8,10,0,6,5,12,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step205980 : Forces 13 101 12 [1,3,0,9,7,8,10,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296845⟩, True.intro⟩, True.intro⟩, step296846⟩, True.intro⟩
  decide +kernel

theorem step131177 : Forces 13 101 11 [1,3,0,9,7,8,10,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205980
  decide +kernel

theorem step131178 : Forces 13 101 11 [1,3,0,9,7,8,0,10,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step131179 : Forces 13 101 11 [1,3,0,9,7,8,0,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72379 : Forces 13 101 10 [1,3,0,9,7,8,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131177⟩, step131178⟩, True.intro⟩, True.intro⟩, step131179⟩, True.intro⟩
  decide +kernel

theorem step131180 : Forces 13 101 11 [1,3,0,0,7,8,9,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296847 : Forces 13 101 13 [1,3,10,0,7,8,9,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296848 : Forces 13 101 13 [1,3,10,12,7,8,9,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296849 : Forces 13 101 13 [1,3,10,0,7,8,9,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296850 : Forces 13 101 13 [1,3,10,0,7,8,9,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205981 : Forces 13 101 12 [1,3,10,0,7,8,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296849⟩, True.intro⟩, True.intro⟩, step296850⟩, True.intro⟩
  decide +kernel

theorem step131181 : Forces 13 101 11 [1,3,10,0,7,8,9,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205981
  decide +kernel

theorem step131182 : Forces 13 101 11 [1,3,0,10,7,8,9,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131183 : Forces 13 101 11 [1,3,0,0,7,8,9,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step131184 : Forces 13 101 11 [1,3,0,0,7,8,9,0,6,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72380 : Forces 13 101 10 [1,3,0,0,7,8,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131181⟩, step131182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131183⟩, True.intro⟩, True.intro⟩, step131184⟩, True.intro⟩
  decide +kernel

theorem step72381 : Forces 13 101 10 [1,3,0,0,7,8,0,9,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step72382 : Forces 13 101 10 [1,3,0,0,7,8,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33609 : Forces 13 101 9 [1,3,0,0,7,8,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72378⟩, step72379⟩, True.intro⟩, True.intro⟩, step72380⟩, step72381⟩, True.intro⟩, True.intro⟩, step72382⟩, True.intro⟩
  decide +kernel

theorem step72383 : Forces 13 101 10 [1,3,0,0,7,0,8,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131185 : Forces 13 101 11 [1,3,9,0,7,0,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step131186 : Forces 13 101 11 [1,3,9,10,7,0,8,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step416542 : Forces 13 101 15 [1,3,9,0,7,10,8,0,6,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416543 : Forces 13 101 15 [1,3,9,14,7,10,8,0,6,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416544 : Forces 13 101 15 [1,3,9,0,7,10,8,14,6,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416545 : Forces 13 101 15 [1,3,9,0,7,10,8,0,6,5,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step374095 : Forces 13 101 14 [1,3,9,0,7,10,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step416542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416544⟩, True.intro⟩, True.intro⟩, step416545⟩, True.intro⟩
  decide +kernel

theorem step296851 : Forces 13 101 13 [1,3,9,0,7,10,8,0,6,5,0,2] [] Required := by
  refine advance 0 3 ?_ step374095
  decide +kernel

theorem step205982 : Forces 13 101 12 [1,3,9,0,7,10,8,0,6,5,0,2] [] Required := by
  refine advance 1 3 ?_ step296851
  decide +kernel

theorem step131187 : Forces 13 101 11 [1,3,9,0,7,10,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205982
  decide +kernel

theorem step131188 : Forces 13 101 11 [1,3,9,0,7,0,8,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step131189 : Forces 13 101 11 [1,3,9,0,7,0,8,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72384 : Forces 13 101 10 [1,3,9,0,7,0,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131186⟩, True.intro⟩, step131187⟩, True.intro⟩, step131188⟩, True.intro⟩, True.intro⟩, step131189⟩, True.intro⟩
  decide +kernel

theorem step131190 : Forces 13 101 11 [1,3,0,9,7,0,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131191 : Forces 13 101 11 [1,3,10,9,7,0,8,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step296852 : Forces 13 101 13 [1,3,0,9,7,10,8,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296853 : Forces 13 101 13 [1,3,12,9,7,10,8,0,6,5,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step296854 : Forces 13 101 13 [1,3,0,9,7,10,8,12,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step296855 : Forces 13 101 13 [1,3,0,9,7,10,8,0,6,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205983 : Forces 13 101 12 [1,3,0,9,7,10,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296854⟩, True.intro⟩, True.intro⟩, step296855⟩, True.intro⟩
  decide +kernel

theorem step131192 : Forces 13 101 11 [1,3,0,9,7,10,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205983
  decide +kernel

theorem step131193 : Forces 13 101 11 [1,3,0,9,7,0,8,10,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step374096 : Forces 13 101 14 [1,3,0,9,7,0,8,0,6,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step374097 : Forces 13 101 14 [1,3,13,9,7,0,8,0,6,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374098 : Forces 13 101 14 [1,3,0,9,7,13,8,0,6,5,10,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step374099 : Forces 13 101 14 [1,3,0,9,7,0,8,13,6,5,10,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step296856 : Forces 13 101 13 [1,3,0,9,7,0,8,0,6,5,10,2] [] Required := by
  refine splitGap ?_ step374096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374097⟩, True.intro⟩, True.intro⟩, step374098⟩, True.intro⟩, step374099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205984 : Forces 13 101 12 [1,3,0,9,7,0,8,0,6,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296856
  decide +kernel

theorem step131194 : Forces 13 101 11 [1,3,0,9,7,0,8,0,6,5,10,2] [] Required := by
  refine advance 8 10 ?_ step205984
  decide +kernel

theorem step72385 : Forces 13 101 10 [1,3,0,9,7,0,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131191⟩, True.intro⟩, True.intro⟩, step131192⟩, True.intro⟩, step131193⟩, True.intro⟩, True.intro⟩, step131194⟩, True.intro⟩
  decide +kernel

theorem step131195 : Forces 13 101 11 [1,3,0,0,7,9,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296857 : Forces 13 101 13 [1,3,10,0,7,9,8,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296858 : Forces 13 101 13 [1,3,10,12,7,9,8,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296859 : Forces 13 101 13 [1,3,10,0,7,9,8,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296860 : Forces 13 101 13 [1,3,10,0,7,9,8,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205985 : Forces 13 101 12 [1,3,10,0,7,9,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296859⟩, True.intro⟩, True.intro⟩, step296860⟩, True.intro⟩
  decide +kernel

theorem step131196 : Forces 13 101 11 [1,3,10,0,7,9,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205985
  decide +kernel

theorem step131197 : Forces 13 101 11 [1,3,0,10,7,9,8,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131198 : Forces 13 101 11 [1,3,0,0,7,9,8,10,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131199 : Forces 13 101 11 [1,3,0,0,7,9,8,0,6,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72386 : Forces 13 101 10 [1,3,0,0,7,9,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131196⟩, step131197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131198⟩, True.intro⟩, True.intro⟩, step131199⟩, True.intro⟩
  decide +kernel

theorem step72387 : Forces 13 101 10 [1,3,0,0,7,0,8,9,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step72388 : Forces 13 101 10 [1,3,0,0,7,0,8,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33610 : Forces 13 101 9 [1,3,0,0,7,0,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72384⟩, step72385⟩, True.intro⟩, step72386⟩, True.intro⟩, step72387⟩, True.intro⟩, True.intro⟩, step72388⟩, True.intro⟩
  decide +kernel

theorem step33611 : Forces 13 101 9 [1,3,0,0,7,0,0,8,6,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step33612 : Forces 13 101 9 [1,3,0,0,7,0,0,0,6,5,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a278c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14750 : Forces 13 101 8 [1,3,0,0,7,0,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step33606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33607⟩, step33608⟩, True.intro⟩, step33609⟩, step33610⟩, step33611⟩, True.intro⟩, True.intro⟩, step33612⟩, True.intro⟩
  decide +kernel

theorem step33613 : Forces 13 101 9 [1,3,0,0,0,7,0,0,6,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33614 : Forces 13 101 9 [1,3,8,0,0,7,0,0,6,5,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step72389 : Forces 13 101 10 [1,3,0,8,0,7,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72390 : Forces 13 101 10 [1,3,9,8,0,7,0,0,6,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step131200 : Forces 13 101 11 [1,3,0,8,9,7,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131201 : Forces 13 101 11 [1,3,10,8,9,7,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step131202 : Forces 13 101 11 [1,3,0,8,9,7,10,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131203 : Forces 13 101 11 [1,3,0,8,9,7,0,10,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131204 : Forces 13 101 11 [1,3,0,8,9,7,0,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72391 : Forces 13 101 10 [1,3,0,8,9,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131202⟩, step131203⟩, True.intro⟩, True.intro⟩, step131204⟩, True.intro⟩
  decide +kernel

theorem step72392 : Forces 13 101 10 [1,3,0,8,0,7,9,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step72393 : Forces 13 101 10 [1,3,0,8,0,7,0,9,6,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step72394 : Forces 13 101 10 [1,3,0,8,0,7,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33615 : Forces 13 101 9 [1,3,0,8,0,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72390⟩, True.intro⟩, step72391⟩, True.intro⟩, step72392⟩, step72393⟩, True.intro⟩, True.intro⟩, step72394⟩, True.intro⟩
  decide +kernel

theorem step72395 : Forces 13 101 10 [1,3,0,0,8,7,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step131205 : Forces 13 101 11 [1,3,9,0,8,7,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839478a41852082902),(1,p 0x3262d4316926990730739468841842082102),(1,p 0xc98b5134473982908)] ?_
  decide +kernel

theorem step131206 : Forces 13 101 11 [1,3,9,10,8,7,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step131207 : Forces 13 101 11 [1,3,9,0,8,7,10,0,6,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step131208 : Forces 13 101 11 [1,3,9,0,8,7,0,10,6,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b48c5a0a92730839468c41852082902),(834,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step131209 : Forces 13 101 11 [1,3,9,0,8,7,0,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72396 : Forces 13 101 10 [1,3,9,0,8,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131206⟩, True.intro⟩, True.intro⟩, step131207⟩, step131208⟩, True.intro⟩, True.intro⟩, step131209⟩, True.intro⟩
  decide +kernel

theorem step131210 : Forces 13 101 11 [1,3,0,9,8,7,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131211 : Forces 13 101 11 [1,3,10,9,8,7,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step131212 : Forces 13 101 11 [1,3,0,9,8,7,10,0,6,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131213 : Forces 13 101 11 [1,3,0,9,8,7,0,10,6,5,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step131214 : Forces 13 101 11 [1,3,0,9,8,7,0,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72397 : Forces 13 101 10 [1,3,0,9,8,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131212⟩, step131213⟩, True.intro⟩, True.intro⟩, step131214⟩, True.intro⟩
  decide +kernel

theorem step131215 : Forces 13 101 11 [1,3,0,0,8,7,9,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296861 : Forces 13 101 13 [1,3,10,0,8,7,9,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296862 : Forces 13 101 13 [1,3,10,12,8,7,9,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296863 : Forces 13 101 13 [1,3,10,0,8,7,9,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296864 : Forces 13 101 13 [1,3,10,0,8,7,9,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205986 : Forces 13 101 12 [1,3,10,0,8,7,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296863⟩, True.intro⟩, True.intro⟩, step296864⟩, True.intro⟩
  decide +kernel

theorem step131216 : Forces 13 101 11 [1,3,10,0,8,7,9,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205986
  decide +kernel

theorem step296865 : Forces 13 101 13 [1,3,0,10,8,7,9,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296866 : Forces 13 101 13 [1,3,12,10,8,7,9,0,6,5,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step296867 : Forces 13 101 13 [1,3,0,10,8,7,9,12,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step296868 : Forces 13 101 13 [1,3,0,10,8,7,9,0,6,5,12,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step205987 : Forces 13 101 12 [1,3,0,10,8,7,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296867⟩, True.intro⟩, True.intro⟩, step296868⟩, True.intro⟩
  decide +kernel

theorem step131217 : Forces 13 101 11 [1,3,0,10,8,7,9,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205987
  decide +kernel

theorem step131218 : Forces 13 101 11 [1,3,0,0,8,7,9,10,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step131219 : Forces 13 101 11 [1,3,0,0,8,7,9,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72398 : Forces 13 101 10 [1,3,0,0,8,7,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131216⟩, step131217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131218⟩, True.intro⟩, True.intro⟩, step131219⟩, True.intro⟩
  decide +kernel

theorem step72399 : Forces 13 101 10 [1,3,0,0,8,7,0,9,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step72400 : Forces 13 101 10 [1,3,0,0,8,7,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33616 : Forces 13 101 9 [1,3,0,0,8,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72396⟩, step72397⟩, True.intro⟩, True.intro⟩, step72398⟩, step72399⟩, True.intro⟩, True.intro⟩, step72400⟩, True.intro⟩
  decide +kernel

theorem step72401 : Forces 13 101 10 [1,3,0,0,0,7,8,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step131220 : Forces 13 101 11 [1,3,9,0,0,7,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step131221 : Forces 13 101 11 [1,3,9,10,0,7,8,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step416546 : Forces 13 101 15 [1,3,9,0,10,7,8,0,6,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416547 : Forces 13 101 15 [1,3,9,14,10,7,8,0,6,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step416548 : Forces 13 101 15 [1,3,9,0,10,7,8,14,6,5,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416549 : Forces 13 101 15 [1,3,9,0,10,7,8,0,6,5,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step374100 : Forces 13 101 14 [1,3,9,0,10,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step416546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416548⟩, True.intro⟩, True.intro⟩, step416549⟩, True.intro⟩
  decide +kernel

theorem step296869 : Forces 13 101 13 [1,3,9,0,10,7,8,0,6,5,0,2] [] Required := by
  refine advance 0 3 ?_ step374100
  decide +kernel

theorem step205988 : Forces 13 101 12 [1,3,9,0,10,7,8,0,6,5,0,2] [] Required := by
  refine advance 1 3 ?_ step296869
  decide +kernel

theorem step131222 : Forces 13 101 11 [1,3,9,0,10,7,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205988
  decide +kernel

theorem step131223 : Forces 13 101 11 [1,3,9,0,0,7,8,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step131224 : Forces 13 101 11 [1,3,9,0,0,7,8,0,6,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72402 : Forces 13 101 10 [1,3,9,0,0,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131221⟩, step131222⟩, True.intro⟩, True.intro⟩, step131223⟩, True.intro⟩, True.intro⟩, step131224⟩, True.intro⟩
  decide +kernel

theorem step72403 : Forces 13 101 10 [1,3,0,9,0,7,8,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step131225 : Forces 13 101 11 [1,3,0,0,9,7,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step296870 : Forces 13 101 13 [1,3,10,0,9,7,8,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step296871 : Forces 13 101 13 [1,3,10,12,9,7,8,0,6,5,0,2] [] Required := by
  refine priced 10001 [(286,p 0xc98b50c5a4b94838a418420a),(571,p 0x64c5a862d254941c420c),(1143,p 0x19316a26420e)] ?_
  decide +kernel

theorem step296872 : Forces 13 101 13 [1,3,10,0,9,7,8,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step296873 : Forces 13 101 13 [1,3,10,0,9,7,8,0,6,5,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step205989 : Forces 13 101 12 [1,3,10,0,9,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296872⟩, True.intro⟩, True.intro⟩, step296873⟩, True.intro⟩
  decide +kernel

theorem step131226 : Forces 13 101 11 [1,3,10,0,9,7,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205989
  decide +kernel

theorem step296874 : Forces 13 101 13 [1,3,0,10,9,7,8,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296875 : Forces 13 101 13 [1,3,12,10,9,7,8,0,6,5,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step296876 : Forces 13 101 13 [1,3,0,10,9,7,8,12,6,5,0,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step296877 : Forces 13 101 13 [1,3,0,10,9,7,8,0,6,5,12,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step205990 : Forces 13 101 12 [1,3,0,10,9,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296876⟩, True.intro⟩, True.intro⟩, step296877⟩, True.intro⟩
  decide +kernel

theorem step131227 : Forces 13 101 11 [1,3,0,10,9,7,8,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205990
  decide +kernel

theorem step131228 : Forces 13 101 11 [1,3,0,0,9,7,8,10,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131229 : Forces 13 101 11 [1,3,0,0,9,7,8,0,6,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72404 : Forces 13 101 10 [1,3,0,0,9,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131226⟩, step131227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131228⟩, True.intro⟩, True.intro⟩, step131229⟩, True.intro⟩
  decide +kernel

theorem step72405 : Forces 13 101 10 [1,3,0,0,0,7,8,9,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step72406 : Forces 13 101 10 [1,3,0,0,0,7,8,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33617 : Forces 13 101 9 [1,3,0,0,0,7,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72402⟩, step72403⟩, step72404⟩, True.intro⟩, True.intro⟩, step72405⟩, True.intro⟩, True.intro⟩, step72406⟩, True.intro⟩
  decide +kernel

theorem step33618 : Forces 13 101 9 [1,3,0,0,0,7,0,8,6,5,0,2] [] Required := by
  refine priced 10001 [(417,p 0x64c5a862d231682a49cc44d34518828c2),(416,p 0x64c5a862d231682a49cc44d2c418820c2),(417,p 0x64c5a862d231682641cc3cd2c418820c2)] ?_
  decide +kernel

theorem step33619 : Forces 13 101 9 [1,3,0,0,0,7,0,0,6,5,8,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14751 : Forces 13 101 8 [1,3,0,0,0,7,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step33613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33614⟩, step33615⟩, step33616⟩, True.intro⟩, step33617⟩, step33618⟩, True.intro⟩, True.intro⟩, step33619⟩, True.intro⟩
  decide +kernel

end Pure13L101
