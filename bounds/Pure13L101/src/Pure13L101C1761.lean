import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44136 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44137 : Forces 13 101 9 [2,1,8,0,7,0,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154524 : Forces 13 101 11 [2,1,0,8,7,0,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step154525 : Forces 13 101 11 [2,1,10,8,7,0,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step236152 : Forces 13 101 12 [2,1,0,8,7,10,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236153 : Forces 13 101 12 [2,1,11,8,7,10,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step236154 : Forces 13 101 12 [2,1,0,8,7,10,6,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step331770 : Forces 13 101 13 [2,1,0,8,7,10,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331771 : Forces 13 101 13 [2,1,12,8,7,10,6,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step331772 : Forces 13 101 13 [2,1,0,8,7,10,6,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step331773 : Forces 13 101 13 [2,1,0,8,7,10,6,0,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236155 : Forces 13 101 12 [2,1,0,8,7,10,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331772⟩, True.intro⟩, step331773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236156 : Forces 13 101 12 [2,1,0,8,7,10,6,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154526 : Forces 13 101 11 [2,1,0,8,7,10,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236154⟩, step236155⟩, step236156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236157 : Forces 13 101 12 [2,1,0,8,7,0,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236158 : Forces 13 101 12 [2,1,11,8,7,0,6,10,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step236159 : Forces 13 101 12 [2,1,0,8,7,11,6,10,0,0,4,5] [] Required := by
  refine priced 10000 [(741,p 0x32c96940a49c4a4c2c518828c2),(370,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step236160 : Forces 13 101 12 [2,1,0,8,7,0,6,10,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236161 : Forces 13 101 12 [2,1,0,8,7,0,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154527 : Forces 13 101 11 [2,1,0,8,7,0,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step236157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236158⟩, True.intro⟩, True.intro⟩, step236159⟩, True.intro⟩, True.intro⟩, step236160⟩, step236161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236162 : Forces 13 101 12 [2,1,0,8,7,0,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236163 : Forces 13 101 12 [2,1,11,8,7,0,6,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331774 : Forces 13 101 13 [2,1,0,8,7,11,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331775 : Forces 13 101 13 [2,1,12,8,7,11,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step331776 : Forces 13 101 13 [2,1,0,8,7,11,6,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331777 : Forces 13 101 13 [2,1,0,8,7,11,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step236164 : Forces 13 101 12 [2,1,0,8,7,11,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331776⟩, True.intro⟩, step331777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236165 : Forces 13 101 12 [2,1,0,8,7,0,6,11,10,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236166 : Forces 13 101 12 [2,1,0,8,7,0,6,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154528 : Forces 13 101 11 [2,1,0,8,7,0,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236163⟩, True.intro⟩, True.intro⟩, step236164⟩, True.intro⟩, step236165⟩, True.intro⟩, step236166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236167 : Forces 13 101 12 [2,1,0,8,7,0,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236168 : Forces 13 101 12 [2,1,11,8,7,0,6,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step331778 : Forces 13 101 13 [2,1,0,8,7,11,6,0,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331779 : Forces 13 101 13 [2,1,12,8,7,11,6,0,0,10,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step331780 : Forces 13 101 13 [2,1,0,8,7,11,6,12,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331781 : Forces 13 101 13 [2,1,0,8,7,11,6,0,12,10,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step236169 : Forces 13 101 12 [2,1,0,8,7,11,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step331778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331780⟩, step331781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331782 : Forces 13 101 13 [2,1,0,8,7,0,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331783 : Forces 13 101 13 [2,1,12,8,7,0,6,11,0,10,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step331784 : Forces 13 101 13 [2,1,0,8,7,12,6,11,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331785 : Forces 13 101 13 [2,1,0,8,7,0,6,11,12,10,4,5] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step236170 : Forces 13 101 12 [2,1,0,8,7,0,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step331782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331783⟩, True.intro⟩, True.intro⟩, step331784⟩, True.intro⟩, True.intro⟩, step331785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331786 : Forces 13 101 13 [2,1,0,8,7,0,6,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331787 : Forces 13 101 13 [2,1,12,8,7,0,6,0,11,10,4,5] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step331788 : Forces 13 101 13 [2,1,0,8,7,12,6,0,11,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331789 : Forces 13 101 13 [2,1,0,8,7,0,6,12,11,10,4,5] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step236171 : Forces 13 101 12 [2,1,0,8,7,0,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step331786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331787⟩, True.intro⟩, True.intro⟩, step331788⟩, True.intro⟩, step331789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154529 : Forces 13 101 11 [2,1,0,8,7,0,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step236167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236168⟩, True.intro⟩, True.intro⟩, step236169⟩, True.intro⟩, step236170⟩, step236171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91206 : Forces 13 101 10 [2,1,0,8,7,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154525⟩, True.intro⟩, True.intro⟩, step154526⟩, True.intro⟩, step154527⟩, step154528⟩, step154529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44138 : Forces 13 101 9 [2,1,0,8,7,0,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91206
  decide +kernel

theorem step154530 : Forces 13 101 11 [2,1,0,0,7,8,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154531 : Forces 13 101 11 [2,1,10,0,7,8,6,0,0,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x19653250712830841478c41852082902),(2381,p 0x65344841c2908),(1905,p 0x264210),(2381,p 0x4a52)] ?_
  decide +kernel

theorem step236172 : Forces 13 101 12 [2,1,0,10,7,8,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236173 : Forces 13 101 12 [2,1,11,10,7,8,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step236174 : Forces 13 101 12 [2,1,0,10,7,8,6,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step331790 : Forces 13 101 13 [2,1,0,10,7,8,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331791 : Forces 13 101 13 [2,1,12,10,7,8,6,0,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step331792 : Forces 13 101 13 [2,1,0,10,7,8,6,12,11,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331793 : Forces 13 101 13 [2,1,0,10,7,8,6,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step236175 : Forces 13 101 12 [2,1,0,10,7,8,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331792⟩, True.intro⟩, step331793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236176 : Forces 13 101 12 [2,1,0,10,7,8,6,0,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154532 : Forces 13 101 11 [2,1,0,10,7,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236174⟩, step236175⟩, step236176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236177 : Forces 13 101 12 [2,1,0,0,7,8,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236178 : Forces 13 101 12 [2,1,11,0,7,8,6,10,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331794 : Forces 13 101 13 [2,1,0,11,7,8,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331795 : Forces 13 101 13 [2,1,12,11,7,8,6,10,0,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step331796 : Forces 13 101 13 [2,1,0,11,7,8,6,10,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331797 : Forces 13 101 13 [2,1,0,11,7,8,6,10,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step236179 : Forces 13 101 12 [2,1,0,11,7,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step331794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331796⟩, step331797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236180 : Forces 13 101 12 [2,1,0,0,7,8,6,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step236181 : Forces 13 101 12 [2,1,0,0,7,8,6,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154533 : Forces 13 101 11 [2,1,0,0,7,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step236177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236178⟩, step236179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236180⟩, step236181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236182 : Forces 13 101 12 [2,1,0,0,7,8,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236183 : Forces 13 101 12 [2,1,11,0,7,8,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331798 : Forces 13 101 13 [2,1,0,11,7,8,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331799 : Forces 13 101 13 [2,1,12,11,7,8,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step331800 : Forces 13 101 13 [2,1,0,11,7,8,6,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331801 : Forces 13 101 13 [2,1,0,11,7,8,6,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step236184 : Forces 13 101 12 [2,1,0,11,7,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331800⟩, True.intro⟩, step331801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236185 : Forces 13 101 12 [2,1,0,0,7,8,6,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step236186 : Forces 13 101 12 [2,1,0,0,7,8,6,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154534 : Forces 13 101 11 [2,1,0,0,7,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236183⟩, step236184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236185⟩, True.intro⟩, step236186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154535 : Forces 13 101 11 [2,1,0,0,7,8,6,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91207 : Forces 13 101 10 [2,1,0,0,7,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154531⟩, step154532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154533⟩, step154534⟩, step154535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44139 : Forces 13 101 9 [2,1,0,0,7,8,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91207
  decide +kernel

theorem step154536 : Forces 13 101 11 [2,1,0,0,7,0,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154537 : Forces 13 101 11 [2,1,10,0,7,0,6,8,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step236187 : Forces 13 101 12 [2,1,0,10,7,0,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236188 : Forces 13 101 12 [2,1,11,10,7,0,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236189 : Forces 13 101 12 [2,1,0,10,7,11,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step236190 : Forces 13 101 12 [2,1,0,10,7,0,6,8,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step331802 : Forces 13 101 13 [2,1,0,10,7,0,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331803 : Forces 13 101 13 [2,1,12,10,7,0,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395538 : Forces 13 101 14 [2,1,0,10,7,12,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395539 : Forces 13 101 14 [2,1,13,10,7,12,6,8,0,11,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step395540 : Forces 13 101 14 [2,1,0,10,7,12,6,8,13,11,4,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step331804 : Forces 13 101 13 [2,1,0,10,7,12,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step395538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331805 : Forces 13 101 13 [2,1,0,10,7,0,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236191 : Forces 13 101 12 [2,1,0,10,7,0,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331803⟩, True.intro⟩, True.intro⟩, step331804⟩, True.intro⟩, True.intro⟩, step331805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154538 : Forces 13 101 11 [2,1,0,10,7,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step236187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236188⟩, True.intro⟩, True.intro⟩, step236189⟩, True.intro⟩, True.intro⟩, step236190⟩, step236191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236192 : Forces 13 101 12 [2,1,0,0,7,10,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236193 : Forces 13 101 12 [2,1,11,0,7,10,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step331806 : Forces 13 101 13 [2,1,0,11,7,10,6,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331807 : Forces 13 101 13 [2,1,12,11,7,10,6,8,0,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step331808 : Forces 13 101 13 [2,1,0,11,7,10,6,8,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331809 : Forces 13 101 13 [2,1,0,11,7,10,6,8,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236194 : Forces 13 101 12 [2,1,0,11,7,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step331806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331808⟩, step331809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331810 : Forces 13 101 13 [2,1,0,0,7,10,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331811 : Forces 13 101 13 [2,1,12,0,7,10,6,8,11,0,4,5] [] Required := by
  refine priced 10004 [(667,p 0x19314918a40b51c78c41862083102),(1333,p 0xb5282108)] ?_
  decide +kernel

theorem step331812 : Forces 13 101 13 [2,1,0,12,7,10,6,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331813 : Forces 13 101 13 [2,1,0,0,7,10,6,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236195 : Forces 13 101 12 [2,1,0,0,7,10,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331811⟩, step331812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331814 : Forces 13 101 13 [2,1,0,0,7,10,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step331815 : Forces 13 101 13 [2,1,12,0,7,10,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395541 : Forces 13 101 14 [2,1,0,12,7,10,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395542 : Forces 13 101 14 [2,1,13,12,7,10,6,8,0,11,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step395543 : Forces 13 101 14 [2,1,0,12,7,10,6,8,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step331816 : Forces 13 101 13 [2,1,0,12,7,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step395541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331817 : Forces 13 101 13 [2,1,0,0,7,10,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236196 : Forces 13 101 12 [2,1,0,0,7,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331815⟩, step331816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154539 : Forces 13 101 11 [2,1,0,0,7,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step236192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236193⟩, step236194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236195⟩, step236196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236197 : Forces 13 101 12 [2,1,0,0,7,0,6,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step236198 : Forces 13 101 12 [2,1,11,0,7,0,6,8,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236199 : Forces 13 101 12 [2,1,0,11,7,0,6,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236200 : Forces 13 101 12 [2,1,0,0,7,11,6,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236201 : Forces 13 101 12 [2,1,0,0,7,0,6,8,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154540 : Forces 13 101 11 [2,1,0,0,7,0,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step236197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236198⟩, step236199⟩, True.intro⟩, step236200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154541 : Forces 13 101 11 [2,1,0,0,7,0,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91208 : Forces 13 101 10 [2,1,0,0,7,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154537⟩, step154538⟩, True.intro⟩, step154539⟩, True.intro⟩, True.intro⟩, step154540⟩, step154541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44140 : Forces 13 101 9 [2,1,0,0,7,0,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91208
  decide +kernel

theorem step154542 : Forces 13 101 11 [2,1,0,0,7,0,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step331818 : Forces 13 101 13 [2,1,10,0,7,0,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step331819 : Forces 13 101 13 [2,1,10,12,7,0,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step428881 : Forces 13 101 15 [2,1,10,0,7,12,6,0,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428882 : Forces 13 101 15 [2,1,10,14,7,12,6,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443140 : Forces 13 101 16 [2,1,10,0,7,12,6,14,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443141 : Forces 13 101 16 [2,1,10,15,7,12,6,14,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step443142 : Forces 13 101 16 [2,1,10,0,7,12,6,14,8,15,4,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step428883 : Forces 13 101 15 [2,1,10,0,7,12,6,14,8,0,4,5] [] Required := by
  refine splitGap ?_ step443140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428884 : Forces 13 101 15 [2,1,10,0,7,12,6,0,8,14,4,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step395544 : Forces 13 101 14 [2,1,10,0,7,12,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step428881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428883⟩, True.intro⟩, step428884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331820 : Forces 13 101 13 [2,1,10,0,7,12,6,0,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395544
  decide +kernel

theorem step428885 : Forces 13 101 15 [2,1,10,0,7,0,6,12,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428886 : Forces 13 101 15 [2,1,10,14,7,0,6,12,8,0,4,5] [] Required := by
  refine priced 6 [(1,p 0x19314922398a)] ?_
  decide +kernel

theorem step428887 : Forces 13 101 15 [2,1,10,0,7,14,6,12,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step428888 : Forces 13 101 15 [2,1,10,0,7,0,6,12,8,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step395545 : Forces 13 101 14 [2,1,10,0,7,0,6,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step428885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428886⟩, True.intro⟩, step428887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331821 : Forces 13 101 13 [2,1,10,0,7,0,6,12,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395545
  decide +kernel

theorem step331822 : Forces 13 101 13 [2,1,10,0,7,0,6,0,8,12,4,5] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step236202 : Forces 13 101 12 [2,1,10,0,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331819⟩, True.intro⟩, step331820⟩, True.intro⟩, step331821⟩, True.intro⟩, step331822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154543 : Forces 13 101 11 [2,1,10,0,7,0,6,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step236202
  decide +kernel

theorem step236203 : Forces 13 101 12 [2,1,0,10,7,0,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236204 : Forces 13 101 12 [2,1,11,10,7,0,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step236205 : Forces 13 101 12 [2,1,0,10,7,11,6,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step236206 : Forces 13 101 12 [2,1,0,10,7,0,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step331823 : Forces 13 101 13 [2,1,0,10,7,0,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331824 : Forces 13 101 13 [2,1,12,10,7,0,6,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331825 : Forces 13 101 13 [2,1,0,10,7,12,6,0,8,11,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step331826 : Forces 13 101 13 [2,1,0,10,7,0,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236207 : Forces 13 101 12 [2,1,0,10,7,0,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step331823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331824⟩, True.intro⟩, True.intro⟩, step331825⟩, True.intro⟩, step331826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154544 : Forces 13 101 11 [2,1,0,10,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236204⟩, True.intro⟩, True.intro⟩, step236205⟩, True.intro⟩, step236206⟩, True.intro⟩, step236207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236208 : Forces 13 101 12 [2,1,0,0,7,10,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395546 : Forces 13 101 14 [2,1,11,0,7,10,6,0,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395547 : Forces 13 101 14 [2,1,11,13,7,10,6,0,8,0,4,5] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step443143 : Forces 13 101 16 [2,1,11,0,7,10,6,13,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443144 : Forces 13 101 16 [2,1,11,15,7,10,6,13,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step443145 : Forces 13 101 16 [2,1,11,0,7,10,6,13,8,15,4,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step428889 : Forces 13 101 15 [2,1,11,0,7,10,6,13,8,0,4,5] [] Required := by
  refine splitGap ?_ step443143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395548 : Forces 13 101 14 [2,1,11,0,7,10,6,13,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428889
  decide +kernel

theorem step395549 : Forces 13 101 14 [2,1,11,0,7,10,6,0,8,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step331827 : Forces 13 101 13 [2,1,11,0,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step395546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395548⟩, True.intro⟩, step395549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236209 : Forces 13 101 12 [2,1,11,0,7,10,6,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331827
  decide +kernel

theorem step331828 : Forces 13 101 13 [2,1,0,11,7,10,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331829 : Forces 13 101 13 [2,1,12,11,7,10,6,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step331830 : Forces 13 101 13 [2,1,0,11,7,10,6,12,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331831 : Forces 13 101 13 [2,1,0,11,7,10,6,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236210 : Forces 13 101 12 [2,1,0,11,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331830⟩, True.intro⟩, step331831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236211 : Forces 13 101 12 [2,1,0,0,7,10,6,11,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236212 : Forces 13 101 12 [2,1,0,0,7,10,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154545 : Forces 13 101 11 [2,1,0,0,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236209⟩, step236210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236211⟩, True.intro⟩, step236212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236213 : Forces 13 101 12 [2,1,0,0,7,0,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395550 : Forces 13 101 14 [2,1,11,0,7,0,6,10,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395551 : Forces 13 101 14 [2,1,11,13,7,0,6,10,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443146 : Forces 13 101 16 [2,1,11,0,7,13,6,10,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443147 : Forces 13 101 16 [2,1,11,15,7,13,6,10,8,0,4,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step443148 : Forces 13 101 16 [2,1,11,0,7,13,6,10,8,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step428890 : Forces 13 101 15 [2,1,11,0,7,13,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step443146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395552 : Forces 13 101 14 [2,1,11,0,7,13,6,10,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428890
  decide +kernel

theorem step395553 : Forces 13 101 14 [2,1,11,0,7,0,6,10,8,13,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step331832 : Forces 13 101 13 [2,1,11,0,7,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step395550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395551⟩, True.intro⟩, step395552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236214 : Forces 13 101 12 [2,1,11,0,7,0,6,10,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331832
  decide +kernel

theorem step236215 : Forces 13 101 12 [2,1,0,11,7,0,6,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236216 : Forces 13 101 12 [2,1,0,0,7,11,6,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236217 : Forces 13 101 12 [2,1,0,0,7,0,6,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154546 : Forces 13 101 11 [2,1,0,0,7,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step236213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236214⟩, step236215⟩, True.intro⟩, step236216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236218 : Forces 13 101 12 [2,1,0,0,7,0,6,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step236219 : Forces 13 101 12 [2,1,11,0,7,0,6,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236220 : Forces 13 101 12 [2,1,0,11,7,0,6,0,8,10,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step236221 : Forces 13 101 12 [2,1,0,0,7,11,6,0,8,10,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236222 : Forces 13 101 12 [2,1,0,0,7,0,6,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154547 : Forces 13 101 11 [2,1,0,0,7,0,6,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step236218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236219⟩, step236220⟩, True.intro⟩, step236221⟩, True.intro⟩, step236222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91209 : Forces 13 101 10 [2,1,0,0,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154543⟩, step154544⟩, True.intro⟩, step154545⟩, True.intro⟩, step154546⟩, True.intro⟩, step154547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44141 : Forces 13 101 9 [2,1,0,0,7,0,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91209
  decide +kernel

theorem step154548 : Forces 13 101 11 [2,1,0,0,7,0,6,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step154549 : Forces 13 101 11 [2,1,10,0,7,0,6,0,0,8,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x5d321071e318a2c420c2104),(1666,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step154550 : Forces 13 101 11 [2,1,0,10,7,0,6,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step154551 : Forces 13 101 11 [2,1,0,0,7,10,6,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step236223 : Forces 13 101 12 [2,1,0,0,7,0,6,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step236224 : Forces 13 101 12 [2,1,11,0,7,0,6,10,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395554 : Forces 13 101 14 [2,1,0,11,7,0,6,10,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395555 : Forces 13 101 14 [2,1,13,11,7,0,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428891 : Forces 13 101 15 [2,1,0,11,7,13,6,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428892 : Forces 13 101 15 [2,1,14,11,7,13,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428893 : Forces 13 101 15 [2,1,0,11,7,13,6,10,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395556 : Forces 13 101 14 [2,1,0,11,7,13,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step428891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395557 : Forces 13 101 14 [2,1,0,11,7,0,6,10,13,8,4,5] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step331833 : Forces 13 101 13 [2,1,0,11,7,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step395554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395555⟩, True.intro⟩, True.intro⟩, step395556⟩, True.intro⟩, True.intro⟩, step395557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236225 : Forces 13 101 12 [2,1,0,11,7,0,6,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331833
  decide +kernel

theorem step236226 : Forces 13 101 12 [2,1,0,0,7,11,6,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step236227 : Forces 13 101 12 [2,1,0,0,7,0,6,10,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154552 : Forces 13 101 11 [2,1,0,0,7,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step236223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236224⟩, step236225⟩, True.intro⟩, step236226⟩, True.intro⟩, True.intro⟩, step236227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154553 : Forces 13 101 11 [2,1,0,0,7,0,6,0,10,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91210 : Forces 13 101 10 [2,1,0,0,7,0,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154549⟩, step154550⟩, True.intro⟩, step154551⟩, True.intro⟩, step154552⟩, step154553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44142 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91210
  decide +kernel

theorem step19675 : Forces 13 101 8 [2,1,0,0,7,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44137⟩, step44138⟩, True.intro⟩, step44139⟩, True.intro⟩, step44140⟩, step44141⟩, step44142⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
