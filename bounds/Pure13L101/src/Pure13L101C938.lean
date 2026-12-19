import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33146 : Forces 13 101 9 [1,3,0,0,6,0,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71150 : Forces 13 101 10 [1,3,8,0,6,0,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step71151 : Forces 13 101 10 [1,3,8,9,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step129186 : Forces 13 101 11 [1,3,8,0,6,9,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step129187 : Forces 13 101 11 [1,3,8,10,6,9,7,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129188 : Forces 13 101 11 [1,3,8,0,6,9,7,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129189 : Forces 13 101 11 [1,3,8,0,6,9,7,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step129190 : Forces 13 101 11 [1,3,8,0,6,9,7,0,5,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71152 : Forces 13 101 10 [1,3,8,0,6,9,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129188⟩, True.intro⟩, step129189⟩, step129190⟩, True.intro⟩
  decide +kernel

theorem step71153 : Forces 13 101 10 [1,3,8,0,6,0,7,9,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step129191 : Forces 13 101 11 [1,3,8,0,6,0,7,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step129192 : Forces 13 101 11 [1,3,8,10,6,0,7,0,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step372735 : Forces 13 101 14 [1,3,8,0,6,10,7,0,5,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372736 : Forces 13 101 14 [1,3,8,13,6,10,7,0,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step372737 : Forces 13 101 14 [1,3,8,0,6,10,7,13,5,9,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a468a41852082902),(2500,p 0xc5ac2108)] ?_
  decide +kernel

theorem step372738 : Forces 13 101 14 [1,3,8,0,6,10,7,0,5,9,13,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step294719 : Forces 13 101 13 [1,3,8,0,6,10,7,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step372735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372737⟩, True.intro⟩, True.intro⟩, step372738⟩, True.intro⟩
  decide +kernel

theorem step203932 : Forces 13 101 12 [1,3,8,0,6,10,7,0,5,9,0,2] [] Required := by
  refine advance 0 3 ?_ step294719
  decide +kernel

theorem step129193 : Forces 13 101 11 [1,3,8,0,6,10,7,0,5,9,0,2] [] Required := by
  refine advance 1 3 ?_ step203932
  decide +kernel

theorem step129194 : Forces 13 101 11 [1,3,8,0,6,0,7,10,5,9,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step129195 : Forces 13 101 11 [1,3,8,0,6,0,7,0,5,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71154 : Forces 13 101 10 [1,3,8,0,6,0,7,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129192⟩, True.intro⟩, step129193⟩, True.intro⟩, step129194⟩, True.intro⟩, True.intro⟩, step129195⟩, True.intro⟩
  decide +kernel

theorem step71155 : Forces 13 101 10 [1,3,8,0,6,0,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33147 : Forces 13 101 9 [1,3,8,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71151⟩, True.intro⟩, step71152⟩, True.intro⟩, step71153⟩, True.intro⟩, step71154⟩, step71155⟩, True.intro⟩
  decide +kernel

theorem step71156 : Forces 13 101 10 [1,3,0,8,6,0,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71157 : Forces 13 101 10 [1,3,9,8,6,0,7,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step129196 : Forces 13 101 11 [1,3,0,8,6,9,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129197 : Forces 13 101 11 [1,3,10,8,6,9,7,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step129198 : Forces 13 101 11 [1,3,0,8,6,9,7,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129199 : Forces 13 101 11 [1,3,0,8,6,9,7,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step203933 : Forces 13 101 12 [1,3,0,8,6,9,7,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203934 : Forces 13 101 12 [1,3,11,8,6,9,7,0,5,0,10,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step203935 : Forces 13 101 12 [1,3,0,8,6,9,7,11,5,0,10,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203936 : Forces 13 101 12 [1,3,0,8,6,9,7,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step129200 : Forces 13 101 11 [1,3,0,8,6,9,7,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203935⟩, True.intro⟩, step203936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71158 : Forces 13 101 10 [1,3,0,8,6,9,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129198⟩, True.intro⟩, step129199⟩, step129200⟩, True.intro⟩
  decide +kernel

theorem step71159 : Forces 13 101 10 [1,3,0,8,6,0,7,9,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step71160 : Forces 13 101 10 [1,3,0,8,6,0,7,0,5,9,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step129201 : Forces 13 101 11 [1,3,0,8,6,0,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129202 : Forces 13 101 11 [1,3,10,8,6,0,7,0,5,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step294720 : Forces 13 101 13 [1,3,0,8,6,10,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294721 : Forces 13 101 13 [1,3,12,8,6,10,7,0,5,0,9,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step294722 : Forces 13 101 13 [1,3,0,8,6,10,7,12,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294723 : Forces 13 101 13 [1,3,0,8,6,10,7,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step203937 : Forces 13 101 12 [1,3,0,8,6,10,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294722⟩, True.intro⟩, step294723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129203 : Forces 13 101 11 [1,3,0,8,6,10,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203937
  decide +kernel

theorem step129204 : Forces 13 101 11 [1,3,0,8,6,0,7,10,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step294724 : Forces 13 101 13 [1,3,0,8,6,0,7,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294725 : Forces 13 101 13 [1,3,12,8,6,0,7,0,5,10,9,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step294726 : Forces 13 101 13 [1,3,0,8,6,12,7,0,5,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step294727 : Forces 13 101 13 [1,3,0,8,6,0,7,12,5,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203938 : Forces 13 101 12 [1,3,0,8,6,0,7,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step294724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294725⟩, True.intro⟩, True.intro⟩, step294726⟩, True.intro⟩, step294727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129205 : Forces 13 101 11 [1,3,0,8,6,0,7,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step203938
  decide +kernel

theorem step71161 : Forces 13 101 10 [1,3,0,8,6,0,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129202⟩, True.intro⟩, True.intro⟩, step129203⟩, True.intro⟩, step129204⟩, True.intro⟩, step129205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33148 : Forces 13 101 9 [1,3,0,8,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71157⟩, True.intro⟩, True.intro⟩, step71158⟩, True.intro⟩, step71159⟩, True.intro⟩, step71160⟩, step71161⟩, True.intro⟩
  decide +kernel

theorem step71162 : Forces 13 101 10 [1,3,0,0,6,8,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step129206 : Forces 13 101 11 [1,3,9,0,6,8,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step129207 : Forces 13 101 11 [1,3,9,10,6,8,7,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step129208 : Forces 13 101 11 [1,3,9,0,6,8,7,10,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129209 : Forces 13 101 11 [1,3,9,0,6,8,7,0,5,10,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step129210 : Forces 13 101 11 [1,3,9,0,6,8,7,0,5,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71163 : Forces 13 101 10 [1,3,9,0,6,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129208⟩, True.intro⟩, step129209⟩, step129210⟩, True.intro⟩
  decide +kernel

theorem step71164 : Forces 13 101 10 [1,3,0,9,6,8,7,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71165 : Forces 13 101 10 [1,3,0,0,6,8,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71166 : Forces 13 101 10 [1,3,0,0,6,8,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129211 : Forces 13 101 11 [1,3,0,0,6,8,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129212 : Forces 13 101 11 [1,3,10,0,6,8,7,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step294728 : Forces 13 101 13 [1,3,0,10,6,8,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294729 : Forces 13 101 13 [1,3,12,10,6,8,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294730 : Forces 13 101 13 [1,3,0,10,6,8,7,12,5,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step294731 : Forces 13 101 13 [1,3,0,10,6,8,7,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step203939 : Forces 13 101 12 [1,3,0,10,6,8,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294730⟩, True.intro⟩, step294731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129213 : Forces 13 101 11 [1,3,0,10,6,8,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203939
  decide +kernel

theorem step129214 : Forces 13 101 11 [1,3,0,0,6,8,7,10,5,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129215 : Forces 13 101 11 [1,3,0,0,6,8,7,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71167 : Forces 13 101 10 [1,3,0,0,6,8,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129212⟩, step129213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129214⟩, True.intro⟩, step129215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33149 : Forces 13 101 9 [1,3,0,0,6,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71163⟩, step71164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71165⟩, True.intro⟩, step71166⟩, step71167⟩, True.intro⟩
  decide +kernel

theorem step33150 : Forces 13 101 9 [1,3,0,0,6,0,7,8,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step71168 : Forces 13 101 10 [1,3,0,0,6,0,7,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71169 : Forces 13 101 10 [1,3,9,0,6,0,7,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129216 : Forces 13 101 11 [1,3,0,9,6,0,7,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129217 : Forces 13 101 11 [1,3,10,9,6,0,7,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step203940 : Forces 13 101 12 [1,3,0,9,6,10,7,0,5,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203941 : Forces 13 101 12 [1,3,11,9,6,10,7,0,5,8,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step203942 : Forces 13 101 12 [1,3,0,9,6,10,7,11,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203943 : Forces 13 101 12 [1,3,0,9,6,10,7,0,5,8,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step129218 : Forces 13 101 11 [1,3,0,9,6,10,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step203940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203942⟩, True.intro⟩, True.intro⟩, step203943⟩, True.intro⟩
  decide +kernel

theorem step129219 : Forces 13 101 11 [1,3,0,9,6,0,7,10,5,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step203944 : Forces 13 101 12 [1,3,0,9,6,0,7,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203945 : Forces 13 101 12 [1,3,11,9,6,0,7,0,5,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step203946 : Forces 13 101 12 [1,3,0,9,6,11,7,0,5,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step203947 : Forces 13 101 12 [1,3,0,9,6,0,7,11,5,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129220 : Forces 13 101 11 [1,3,0,9,6,0,7,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step203944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203945⟩, True.intro⟩, True.intro⟩, step203946⟩, True.intro⟩, step203947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71170 : Forces 13 101 10 [1,3,0,9,6,0,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129217⟩, True.intro⟩, True.intro⟩, step129218⟩, True.intro⟩, step129219⟩, True.intro⟩, True.intro⟩, step129220⟩, True.intro⟩
  decide +kernel

theorem step129221 : Forces 13 101 11 [1,3,0,0,6,9,7,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129222 : Forces 13 101 11 [1,3,10,0,6,9,7,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step129223 : Forces 13 101 11 [1,3,0,10,6,9,7,0,5,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129224 : Forces 13 101 11 [1,3,0,0,6,9,7,10,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step203948 : Forces 13 101 12 [1,3,0,0,6,9,7,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step203949 : Forces 13 101 12 [1,3,11,0,6,9,7,0,5,8,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step415914 : Forces 13 101 15 [1,3,0,11,6,9,7,0,5,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415915 : Forces 13 101 15 [1,3,14,11,6,9,7,0,5,8,10,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step415916 : Forces 13 101 15 [1,3,0,11,6,9,7,14,5,8,10,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step372739 : Forces 13 101 14 [1,3,0,11,6,9,7,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step415914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294732 : Forces 13 101 13 [1,3,0,11,6,9,7,0,5,8,10,2] [] Required := by
  refine advance 8 10 ?_ step372739
  decide +kernel

theorem step203950 : Forces 13 101 12 [1,3,0,11,6,9,7,0,5,8,10,2] [] Required := by
  refine advance 10 12 ?_ step294732
  decide +kernel

theorem step203951 : Forces 13 101 12 [1,3,0,0,6,9,7,11,5,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129225 : Forces 13 101 11 [1,3,0,0,6,9,7,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step203948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203949⟩, step203950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71171 : Forces 13 101 10 [1,3,0,0,6,9,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129222⟩, step129223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129224⟩, True.intro⟩, True.intro⟩, step129225⟩, True.intro⟩
  decide +kernel

theorem step71172 : Forces 13 101 10 [1,3,0,0,6,0,7,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step129226 : Forces 13 101 11 [1,3,0,0,6,0,7,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129227 : Forces 13 101 11 [1,3,10,0,6,0,7,0,5,8,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step294733 : Forces 13 101 13 [1,3,0,10,6,0,7,0,5,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294734 : Forces 13 101 13 [1,3,12,10,6,0,7,0,5,8,9,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step294735 : Forces 13 101 13 [1,3,0,10,6,12,7,0,5,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step294736 : Forces 13 101 13 [1,3,0,10,6,0,7,12,5,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step203952 : Forces 13 101 12 [1,3,0,10,6,0,7,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step294733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294734⟩, True.intro⟩, True.intro⟩, step294735⟩, True.intro⟩, step294736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129228 : Forces 13 101 11 [1,3,0,10,6,0,7,0,5,8,9,2] [] Required := by
  refine advance 10 12 ?_ step203952
  decide +kernel

theorem step129229 : Forces 13 101 11 [1,3,0,0,6,10,7,0,5,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step129230 : Forces 13 101 11 [1,3,0,0,6,0,7,10,5,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step71173 : Forces 13 101 10 [1,3,0,0,6,0,7,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129227⟩, step129228⟩, True.intro⟩, step129229⟩, True.intro⟩, step129230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33151 : Forces 13 101 9 [1,3,0,0,6,0,7,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71169⟩, step71170⟩, True.intro⟩, step71171⟩, True.intro⟩, step71172⟩, True.intro⟩, True.intro⟩, step71173⟩, True.intro⟩
  decide +kernel

theorem step71174 : Forces 13 101 10 [1,3,0,0,6,0,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step203953 : Forces 13 101 12 [1,3,9,0,6,0,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step203954 : Forces 13 101 12 [1,3,9,11,6,0,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step415917 : Forces 13 101 15 [1,3,9,0,6,11,7,0,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437040 : Forces 13 101 16 [1,3,9,14,6,11,7,0,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437041 : Forces 13 101 16 [1,3,9,14,6,11,7,15,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step437042 : Forces 13 101 16 [1,3,9,14,6,11,7,0,5,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step415918 : Forces 13 101 15 [1,3,9,14,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step437040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437041⟩, True.intro⟩, step437042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437043 : Forces 13 101 16 [1,3,9,0,6,11,7,14,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437044 : Forces 13 101 16 [1,3,9,15,6,11,7,14,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step446125 : Forces 13 101 17 [1,3,9,0,6,11,7,14,5,15,8,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step446126 : Forces 13 101 17 [1,3,9,16,6,11,7,14,5,15,8,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step437045 : Forces 13 101 16 [1,3,9,0,6,11,7,14,5,15,8,2] [] Required := by
  refine splitGap ?_ step446125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415919 : Forces 13 101 15 [1,3,9,0,6,11,7,14,5,0,8,2] [] Required := by
  refine splitGap ?_ step437043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415920 : Forces 13 101 15 [1,3,9,0,6,11,7,0,5,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step372740 : Forces 13 101 14 [1,3,9,0,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step415917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415919⟩, True.intro⟩, step415920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294737 : Forces 13 101 13 [1,3,9,0,6,11,7,0,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step372740
  decide +kernel

theorem step203955 : Forces 13 101 12 [1,3,9,0,6,11,7,0,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step294737
  decide +kernel

theorem step415921 : Forces 13 101 15 [1,3,9,0,6,0,7,11,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step415922 : Forces 13 101 15 [1,3,9,14,6,0,7,11,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step437046 : Forces 13 101 16 [1,3,9,0,6,14,7,11,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437047 : Forces 13 101 16 [1,3,9,15,6,14,7,11,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437048 : Forces 13 101 16 [1,3,9,0,6,14,7,11,5,15,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step415923 : Forces 13 101 15 [1,3,9,0,6,14,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step437046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437049 : Forces 13 101 16 [1,3,9,0,6,0,7,11,5,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437050 : Forces 13 101 16 [1,3,9,15,6,0,7,11,5,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step437051 : Forces 13 101 16 [1,3,9,0,6,15,7,11,5,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step415924 : Forces 13 101 15 [1,3,9,0,6,0,7,11,5,14,8,2] [] Required := by
  refine splitGap ?_ step437049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437050⟩, True.intro⟩, step437051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372741 : Forces 13 101 14 [1,3,9,0,6,0,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step415921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415922⟩, True.intro⟩, step415923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294738 : Forces 13 101 13 [1,3,9,0,6,0,7,11,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step372741
  decide +kernel

theorem step203956 : Forces 13 101 12 [1,3,9,0,6,0,7,11,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step294738
  decide +kernel

theorem step415925 : Forces 13 101 15 [1,3,9,0,6,0,7,0,5,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step415926 : Forces 13 101 15 [1,3,9,14,6,0,7,0,5,11,8,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step415927 : Forces 13 101 15 [1,3,9,0,6,14,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step415928 : Forces 13 101 15 [1,3,9,0,6,0,7,14,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step372742 : Forces 13 101 14 [1,3,9,0,6,0,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step415925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415926⟩, True.intro⟩, step415927⟩, True.intro⟩, step415928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294739 : Forces 13 101 13 [1,3,9,0,6,0,7,0,5,11,8,2] [] Required := by
  refine advance 0 3 ?_ step372742
  decide +kernel

theorem step203957 : Forces 13 101 12 [1,3,9,0,6,0,7,0,5,11,8,2] [] Required := by
  refine advance 1 3 ?_ step294739
  decide +kernel

theorem step129231 : Forces 13 101 11 [1,3,9,0,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203954⟩, True.intro⟩, step203955⟩, True.intro⟩, step203956⟩, True.intro⟩, step203957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71175 : Forces 13 101 10 [1,3,9,0,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129231
  decide +kernel

theorem step203958 : Forces 13 101 12 [1,3,0,9,6,0,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203959 : Forces 13 101 12 [1,3,11,9,6,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step294740 : Forces 13 101 13 [1,3,0,9,6,11,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294741 : Forces 13 101 13 [1,3,12,9,6,11,7,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step294742 : Forces 13 101 13 [1,3,0,9,6,11,7,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294743 : Forces 13 101 13 [1,3,0,9,6,11,7,0,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203960 : Forces 13 101 12 [1,3,0,9,6,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294742⟩, True.intro⟩, step294743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294744 : Forces 13 101 13 [1,3,0,9,6,0,7,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294745 : Forces 13 101 13 [1,3,12,9,6,0,7,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294746 : Forces 13 101 13 [1,3,0,9,6,12,7,11,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294747 : Forces 13 101 13 [1,3,0,9,6,0,7,11,5,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step203961 : Forces 13 101 12 [1,3,0,9,6,0,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294745⟩, True.intro⟩, True.intro⟩, step294746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294748 : Forces 13 101 13 [1,3,0,9,6,0,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294749 : Forces 13 101 13 [1,3,12,9,6,0,7,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step294750 : Forces 13 101 13 [1,3,0,9,6,12,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step294751 : Forces 13 101 13 [1,3,0,9,6,0,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step203962 : Forces 13 101 12 [1,3,0,9,6,0,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294749⟩, True.intro⟩, True.intro⟩, step294750⟩, True.intro⟩, step294751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129232 : Forces 13 101 11 [1,3,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203959⟩, True.intro⟩, True.intro⟩, step203960⟩, True.intro⟩, step203961⟩, True.intro⟩, step203962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71176 : Forces 13 101 10 [1,3,0,9,6,0,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129232
  decide +kernel

theorem step203963 : Forces 13 101 12 [1,3,0,0,6,9,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step203964 : Forces 13 101 12 [1,3,11,0,6,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step294752 : Forces 13 101 13 [1,3,0,11,6,9,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294753 : Forces 13 101 13 [1,3,12,11,6,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294754 : Forces 13 101 13 [1,3,0,11,6,9,7,12,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294755 : Forces 13 101 13 [1,3,0,11,6,9,7,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step203965 : Forces 13 101 12 [1,3,0,11,6,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294754⟩, True.intro⟩, step294755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203966 : Forces 13 101 12 [1,3,0,0,6,9,7,11,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203967 : Forces 13 101 12 [1,3,0,0,6,9,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129233 : Forces 13 101 11 [1,3,0,0,6,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203964⟩, step203965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203966⟩, True.intro⟩, step203967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71177 : Forces 13 101 10 [1,3,0,0,6,9,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129233
  decide +kernel

theorem step203968 : Forces 13 101 12 [1,3,0,0,6,0,7,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203969 : Forces 13 101 12 [1,3,11,0,6,0,7,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294756 : Forces 13 101 13 [1,3,0,11,6,0,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294757 : Forces 13 101 13 [1,3,12,11,6,0,7,9,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step294758 : Forces 13 101 13 [1,3,0,11,6,12,7,9,5,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294759 : Forces 13 101 13 [1,3,0,11,6,0,7,9,5,12,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step203970 : Forces 13 101 12 [1,3,0,11,6,0,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294757⟩, True.intro⟩, True.intro⟩, step294758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294760 : Forces 13 101 13 [1,3,0,0,6,11,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294761 : Forces 13 101 13 [1,3,12,0,6,11,7,9,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step294762 : Forces 13 101 13 [1,3,0,12,6,11,7,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294763 : Forces 13 101 13 [1,3,0,0,6,11,7,9,5,12,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step203971 : Forces 13 101 12 [1,3,0,0,6,11,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294761⟩, step294762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203972 : Forces 13 101 12 [1,3,0,0,6,0,7,9,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129234 : Forces 13 101 11 [1,3,0,0,6,0,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203969⟩, step203970⟩, True.intro⟩, step203971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71178 : Forces 13 101 10 [1,3,0,0,6,0,7,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129234
  decide +kernel

theorem step203973 : Forces 13 101 12 [1,3,0,0,6,0,7,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step203974 : Forces 13 101 12 [1,3,11,0,6,0,7,0,5,9,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step203975 : Forces 13 101 12 [1,3,0,11,6,0,7,0,5,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step203976 : Forces 13 101 12 [1,3,0,0,6,11,7,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step203977 : Forces 13 101 12 [1,3,0,0,6,0,7,11,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step129235 : Forces 13 101 11 [1,3,0,0,6,0,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step203973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203974⟩, step203975⟩, True.intro⟩, step203976⟩, True.intro⟩, step203977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71179 : Forces 13 101 10 [1,3,0,0,6,0,7,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129235
  decide +kernel

theorem step33152 : Forces 13 101 9 [1,3,0,0,6,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71175⟩, step71176⟩, True.intro⟩, step71177⟩, True.intro⟩, step71178⟩, True.intro⟩, step71179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14655 : Forces 13 101 8 [1,3,0,0,6,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33147⟩, step33148⟩, True.intro⟩, step33149⟩, True.intro⟩, step33150⟩, True.intro⟩, step33151⟩, step33152⟩, True.intro⟩
  decide +kernel

theorem step33153 : Forces 13 101 9 [1,3,0,0,6,0,0,7,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33154 : Forces 13 101 9 [1,3,8,0,6,0,0,7,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step33155 : Forces 13 101 9 [1,3,0,8,6,0,0,7,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step71180 : Forces 13 101 10 [1,3,0,0,6,8,0,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step71181 : Forces 13 101 10 [1,3,9,0,6,8,0,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71182 : Forces 13 101 10 [1,3,0,9,6,8,0,7,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step71183 : Forces 13 101 10 [1,3,0,0,6,8,9,7,5,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step71184 : Forces 13 101 10 [1,3,0,0,6,8,0,7,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129236 : Forces 13 101 11 [1,3,0,0,6,8,0,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step129237 : Forces 13 101 11 [1,3,10,0,6,8,0,7,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step129238 : Forces 13 101 11 [1,3,0,10,6,8,0,7,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step129239 : Forces 13 101 11 [1,3,0,0,6,8,10,7,5,0,9,2] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step129240 : Forces 13 101 11 [1,3,0,0,6,8,0,7,5,10,9,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step71185 : Forces 13 101 10 [1,3,0,0,6,8,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129237⟩, step129238⟩, True.intro⟩, True.intro⟩, step129239⟩, True.intro⟩, True.intro⟩, step129240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33156 : Forces 13 101 9 [1,3,0,0,6,8,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71181⟩, step71182⟩, True.intro⟩, True.intro⟩, step71183⟩, True.intro⟩, True.intro⟩, step71184⟩, step71185⟩, True.intro⟩
  decide +kernel

theorem step33157 : Forces 13 101 9 [1,3,0,0,6,0,8,7,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step33158 : Forces 13 101 9 [1,3,0,0,6,0,0,7,5,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71186 : Forces 13 101 10 [1,3,0,0,6,0,0,7,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71187 : Forces 13 101 10 [1,3,9,0,6,0,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step203978 : Forces 13 101 12 [1,3,0,9,6,0,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203979 : Forces 13 101 12 [1,3,11,9,6,0,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step372743 : Forces 13 101 14 [1,3,0,9,6,11,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372744 : Forces 13 101 14 [1,3,13,9,6,11,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step372745 : Forces 13 101 14 [1,3,0,9,6,11,13,7,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step372746 : Forces 13 101 14 [1,3,0,9,6,11,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step294764 : Forces 13 101 13 [1,3,0,9,6,11,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372745⟩, True.intro⟩, True.intro⟩, step372746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203980 : Forces 13 101 12 [1,3,0,9,6,11,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294764
  decide +kernel

theorem step372747 : Forces 13 101 14 [1,3,0,9,6,0,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415929 : Forces 13 101 15 [1,3,13,9,6,0,11,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415930 : Forces 13 101 15 [1,3,13,9,6,14,11,7,5,0,8,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step415931 : Forces 13 101 15 [1,3,13,9,6,0,11,7,5,14,8,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step372748 : Forces 13 101 14 [1,3,13,9,6,0,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372749 : Forces 13 101 14 [1,3,0,9,6,13,11,7,5,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step372750 : Forces 13 101 14 [1,3,0,9,6,0,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step294765 : Forces 13 101 13 [1,3,0,9,6,0,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372748⟩, True.intro⟩, True.intro⟩, step372749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203981 : Forces 13 101 12 [1,3,0,9,6,0,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294765
  decide +kernel

theorem step203982 : Forces 13 101 12 [1,3,0,9,6,0,0,7,5,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step129241 : Forces 13 101 11 [1,3,0,9,6,0,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203979⟩, True.intro⟩, True.intro⟩, step203980⟩, step203981⟩, True.intro⟩, True.intro⟩, step203982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71188 : Forces 13 101 10 [1,3,0,9,6,0,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129241
  decide +kernel

theorem step203983 : Forces 13 101 12 [1,3,0,0,6,9,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203984 : Forces 13 101 12 [1,3,11,0,6,9,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step372751 : Forces 13 101 14 [1,3,0,11,6,9,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372752 : Forces 13 101 14 [1,3,13,11,6,9,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step372753 : Forces 13 101 14 [1,3,0,11,6,9,13,7,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step372754 : Forces 13 101 14 [1,3,0,11,6,9,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step294766 : Forces 13 101 13 [1,3,0,11,6,9,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372753⟩, True.intro⟩, True.intro⟩, step372754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203985 : Forces 13 101 12 [1,3,0,11,6,9,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294766
  decide +kernel

theorem step372755 : Forces 13 101 14 [1,3,0,0,6,9,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415932 : Forces 13 101 15 [1,3,13,0,6,9,11,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415933 : Forces 13 101 15 [1,3,13,14,6,9,11,7,5,0,8,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step415934 : Forces 13 101 15 [1,3,13,0,6,9,11,7,5,14,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step372756 : Forces 13 101 14 [1,3,13,0,6,9,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372757 : Forces 13 101 14 [1,3,0,13,6,9,11,7,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step372758 : Forces 13 101 14 [1,3,0,0,6,9,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step294767 : Forces 13 101 13 [1,3,0,0,6,9,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372756⟩, step372757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203986 : Forces 13 101 12 [1,3,0,0,6,9,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294767
  decide +kernel

theorem step372759 : Forces 13 101 14 [1,3,0,0,6,9,0,7,5,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step372760 : Forces 13 101 14 [1,3,13,0,6,9,0,7,5,11,8,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step372761 : Forces 13 101 14 [1,3,0,13,6,9,0,7,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step372762 : Forces 13 101 14 [1,3,0,0,6,9,13,7,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step294768 : Forces 13 101 13 [1,3,0,0,6,9,0,7,5,11,8,2] [] Required := by
  refine splitGap ?_ step372759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372760⟩, step372761⟩, True.intro⟩, True.intro⟩, step372762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203987 : Forces 13 101 12 [1,3,0,0,6,9,0,7,5,11,8,2] [] Required := by
  refine advance 7 9 ?_ step294768
  decide +kernel

theorem step129242 : Forces 13 101 11 [1,3,0,0,6,9,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203984⟩, step203985⟩, True.intro⟩, True.intro⟩, step203986⟩, True.intro⟩, True.intro⟩, step203987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71189 : Forces 13 101 10 [1,3,0,0,6,9,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129242
  decide +kernel

theorem step203988 : Forces 13 101 12 [1,3,0,0,6,0,9,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step372763 : Forces 13 101 14 [1,3,11,0,6,0,9,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step372764 : Forces 13 101 14 [1,3,11,13,6,0,9,7,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c83143188),(2,p 0x318c)] ?_
  decide +kernel

theorem step449692 : Forces 13 101 18 [1,3,11,0,6,13,9,7,5,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449693 : Forces 13 101 18 [1,3,11,17,6,13,9,7,5,0,8,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step449694 : Forces 13 101 18 [1,3,11,0,6,13,9,7,5,17,8,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step446127 : Forces 13 101 17 [1,3,11,0,6,13,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step449692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437052 : Forces 13 101 16 [1,3,11,0,6,13,9,7,5,0,8,2] [] Required := by
  refine advance 6 8 ?_ step446127
  decide +kernel

theorem step415935 : Forces 13 101 15 [1,3,11,0,6,13,9,7,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step437052
  decide +kernel

theorem step372765 : Forces 13 101 14 [1,3,11,0,6,13,9,7,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step415935
  decide +kernel

theorem step372766 : Forces 13 101 14 [1,3,11,0,6,0,9,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step294769 : Forces 13 101 13 [1,3,11,0,6,0,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372764⟩, True.intro⟩, step372765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203989 : Forces 13 101 12 [1,3,11,0,6,0,9,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294769
  decide +kernel

theorem step203990 : Forces 13 101 12 [1,3,0,11,6,0,9,7,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931439882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step203991 : Forces 13 101 12 [1,3,0,0,6,11,9,7,5,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step203992 : Forces 13 101 12 [1,3,0,0,6,0,9,7,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129243 : Forces 13 101 11 [1,3,0,0,6,0,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203989⟩, step203990⟩, True.intro⟩, step203991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71190 : Forces 13 101 10 [1,3,0,0,6,0,9,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129243
  decide +kernel

theorem step71191 : Forces 13 101 10 [1,3,0,0,6,0,0,7,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33159 : Forces 13 101 9 [1,3,0,0,6,0,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step71186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71187⟩, step71188⟩, True.intro⟩, step71189⟩, step71190⟩, True.intro⟩, True.intro⟩, step71191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14656 : Forces 13 101 8 [1,3,0,0,6,0,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step33153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33154⟩, step33155⟩, True.intro⟩, step33156⟩, step33157⟩, True.intro⟩, True.intro⟩, step33158⟩, step33159⟩, True.intro⟩
  decide +kernel

end Pure13L101
