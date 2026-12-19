import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32532 : Forces 13 101 9 [1,3,0,6,0,0,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step32533 : Forces 13 101 9 [1,3,8,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step126712 : Forces 13 101 11 [1,3,0,6,8,0,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126713 : Forces 13 101 11 [1,3,10,6,8,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step200947 : Forces 13 101 12 [1,3,0,6,8,10,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200948 : Forces 13 101 12 [1,3,11,6,8,10,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step291151 : Forces 13 101 13 [1,3,0,6,8,10,5,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291152 : Forces 13 101 13 [1,3,12,6,8,10,5,11,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291153 : Forces 13 101 13 [1,3,0,6,8,10,5,11,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step370231 : Forces 13 101 14 [1,3,0,6,8,10,5,11,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370232 : Forces 13 101 14 [1,3,13,6,8,10,5,11,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step370233 : Forces 13 101 14 [1,3,0,6,8,10,5,11,13,12,7,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step291154 : Forces 13 101 13 [1,3,0,6,8,10,5,11,0,12,7,2] [] Required := by
  refine splitGap ?_ step370231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200949 : Forces 13 101 12 [1,3,0,6,8,10,5,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step291151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291153⟩, step291154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291155 : Forces 13 101 13 [1,3,0,6,8,10,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291156 : Forces 13 101 13 [1,3,12,6,8,10,5,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291157 : Forces 13 101 13 [1,3,0,6,8,10,5,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step291158 : Forces 13 101 13 [1,3,0,6,8,10,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step200950 : Forces 13 101 12 [1,3,0,6,8,10,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step291155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291157⟩, True.intro⟩, step291158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200951 : Forces 13 101 12 [1,3,0,6,8,10,5,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step126714 : Forces 13 101 11 [1,3,0,6,8,10,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step200947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200949⟩, step200950⟩, step200951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200952 : Forces 13 101 12 [1,3,0,6,8,0,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200953 : Forces 13 101 12 [1,3,11,6,8,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291159 : Forces 13 101 13 [1,3,0,6,8,11,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291160 : Forces 13 101 13 [1,3,12,6,8,11,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step370234 : Forces 13 101 14 [1,3,0,6,8,11,5,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370235 : Forces 13 101 14 [1,3,13,6,8,11,5,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step370236 : Forces 13 101 14 [1,3,0,6,8,11,5,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291161 : Forces 13 101 13 [1,3,0,6,8,11,5,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step370234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291162 : Forces 13 101 13 [1,3,0,6,8,11,5,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200954 : Forces 13 101 12 [1,3,0,6,8,11,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291161⟩, step291162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291163 : Forces 13 101 13 [1,3,0,6,8,0,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291164 : Forces 13 101 13 [1,3,12,6,8,0,5,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step291165 : Forces 13 101 13 [1,3,0,6,8,12,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291166 : Forces 13 101 13 [1,3,0,6,8,0,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200955 : Forces 13 101 12 [1,3,0,6,8,0,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step291163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291164⟩, True.intro⟩, True.intro⟩, step291165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291167 : Forces 13 101 13 [1,3,0,6,8,0,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291168 : Forces 13 101 13 [1,3,12,6,8,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291169 : Forces 13 101 13 [1,3,0,6,8,12,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step370237 : Forces 13 101 14 [1,3,0,6,8,0,5,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370238 : Forces 13 101 14 [1,3,13,6,8,0,5,10,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step370239 : Forces 13 101 14 [1,3,0,6,8,13,5,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step291170 : Forces 13 101 13 [1,3,0,6,8,0,5,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step370237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370238⟩, True.intro⟩, True.intro⟩, step370239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200956 : Forces 13 101 12 [1,3,0,6,8,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step291167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291168⟩, True.intro⟩, True.intro⟩, step291169⟩, True.intro⟩, True.intro⟩, step291170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126715 : Forces 13 101 11 [1,3,0,6,8,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step200952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200953⟩, True.intro⟩, True.intro⟩, step200954⟩, True.intro⟩, True.intro⟩, step200955⟩, step200956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200957 : Forces 13 101 12 [1,3,0,6,8,0,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200958 : Forces 13 101 12 [1,3,11,6,8,0,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step291171 : Forces 13 101 13 [1,3,0,6,8,11,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291172 : Forces 13 101 13 [1,3,12,6,8,11,5,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step370240 : Forces 13 101 14 [1,3,0,6,8,11,5,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370241 : Forces 13 101 14 [1,3,13,6,8,11,5,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step370242 : Forces 13 101 14 [1,3,0,6,8,11,5,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291173 : Forces 13 101 13 [1,3,0,6,8,11,5,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step370240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291174 : Forces 13 101 13 [1,3,0,6,8,11,5,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200959 : Forces 13 101 12 [1,3,0,6,8,11,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291173⟩, True.intro⟩, step291174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291175 : Forces 13 101 13 [1,3,0,6,8,0,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291176 : Forces 13 101 13 [1,3,12,6,8,0,5,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step291177 : Forces 13 101 13 [1,3,0,6,8,12,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291178 : Forces 13 101 13 [1,3,0,6,8,0,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200960 : Forces 13 101 12 [1,3,0,6,8,0,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step291175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291176⟩, True.intro⟩, True.intro⟩, step291177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291179 : Forces 13 101 13 [1,3,0,6,8,0,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291180 : Forces 13 101 13 [1,3,12,6,8,0,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291181 : Forces 13 101 13 [1,3,0,6,8,12,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step370243 : Forces 13 101 14 [1,3,0,6,8,0,5,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370244 : Forces 13 101 14 [1,3,13,6,8,0,5,12,10,11,7,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step370245 : Forces 13 101 14 [1,3,0,6,8,13,5,12,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step291182 : Forces 13 101 13 [1,3,0,6,8,0,5,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step370243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370244⟩, True.intro⟩, True.intro⟩, step370245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200961 : Forces 13 101 12 [1,3,0,6,8,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step291179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291180⟩, True.intro⟩, True.intro⟩, step291181⟩, True.intro⟩, step291182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126716 : Forces 13 101 11 [1,3,0,6,8,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step200957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200958⟩, True.intro⟩, True.intro⟩, step200959⟩, True.intro⟩, step200960⟩, True.intro⟩, step200961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200962 : Forces 13 101 12 [1,3,0,6,8,0,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200963 : Forces 13 101 12 [1,3,11,6,8,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200964 : Forces 13 101 12 [1,3,0,6,8,11,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step291183 : Forces 13 101 13 [1,3,0,6,8,0,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291184 : Forces 13 101 13 [1,3,12,6,8,0,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291185 : Forces 13 101 13 [1,3,0,6,8,12,5,11,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step370246 : Forces 13 101 14 [1,3,0,6,8,0,5,11,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370247 : Forces 13 101 14 [1,3,13,6,8,0,5,11,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step370248 : Forces 13 101 14 [1,3,0,6,8,13,5,11,12,10,7,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step291186 : Forces 13 101 13 [1,3,0,6,8,0,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step370246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370247⟩, True.intro⟩, True.intro⟩, step370248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200965 : Forces 13 101 12 [1,3,0,6,8,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step291183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291184⟩, True.intro⟩, True.intro⟩, step291185⟩, True.intro⟩, True.intro⟩, step291186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291187 : Forces 13 101 13 [1,3,0,6,8,0,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291188 : Forces 13 101 13 [1,3,12,6,8,0,5,0,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step291189 : Forces 13 101 13 [1,3,0,6,8,12,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291190 : Forces 13 101 13 [1,3,0,6,8,0,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step200966 : Forces 13 101 12 [1,3,0,6,8,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step291187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291188⟩, True.intro⟩, True.intro⟩, step291189⟩, True.intro⟩, step291190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126717 : Forces 13 101 11 [1,3,0,6,8,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step200962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200963⟩, True.intro⟩, True.intro⟩, step200964⟩, True.intro⟩, step200965⟩, step200966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69550 : Forces 13 101 10 [1,3,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step126712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126713⟩, True.intro⟩, True.intro⟩, step126714⟩, True.intro⟩, step126715⟩, step126716⟩, step126717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32534 : Forces 13 101 9 [1,3,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69550
  decide +kernel

theorem step126718 : Forces 13 101 11 [1,3,0,6,0,8,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126719 : Forces 13 101 11 [1,3,10,6,0,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step200967 : Forces 13 101 12 [1,3,0,6,10,8,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step200968 : Forces 13 101 12 [1,3,11,6,10,8,5,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step200969 : Forces 13 101 12 [1,3,0,6,10,8,5,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291191 : Forces 13 101 13 [1,3,0,6,10,8,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291192 : Forces 13 101 13 [1,3,12,6,10,8,5,0,11,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step291193 : Forces 13 101 13 [1,3,0,6,10,8,5,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step291194 : Forces 13 101 13 [1,3,0,6,10,8,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step200970 : Forces 13 101 12 [1,3,0,6,10,8,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step291191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291193⟩, True.intro⟩, step291194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200971 : Forces 13 101 12 [1,3,0,6,10,8,5,0,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step126720 : Forces 13 101 11 [1,3,0,6,10,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step200967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200969⟩, step200970⟩, step200971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200972 : Forces 13 101 12 [1,3,0,6,0,8,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200973 : Forces 13 101 12 [1,3,11,6,0,8,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291195 : Forces 13 101 13 [1,3,0,6,11,8,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291196 : Forces 13 101 13 [1,3,12,6,11,8,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step414690 : Forces 13 101 15 [1,3,0,6,11,8,5,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414691 : Forces 13 101 15 [1,3,14,6,11,8,5,10,12,0,7,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step414692 : Forces 13 101 15 [1,3,0,6,11,8,5,10,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370249 : Forces 13 101 14 [1,3,0,6,11,8,5,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step414690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291197 : Forces 13 101 13 [1,3,0,6,11,8,5,10,12,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370249
  decide +kernel

theorem step291198 : Forces 13 101 13 [1,3,0,6,11,8,5,10,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200974 : Forces 13 101 12 [1,3,0,6,11,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291197⟩, step291198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291199 : Forces 13 101 13 [1,3,0,6,0,8,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291200 : Forces 13 101 13 [1,3,12,6,0,8,5,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step291201 : Forces 13 101 13 [1,3,0,6,12,8,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291202 : Forces 13 101 13 [1,3,0,6,0,8,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200975 : Forces 13 101 12 [1,3,0,6,0,8,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step291199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291200⟩, True.intro⟩, step291201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291203 : Forces 13 101 13 [1,3,0,6,0,8,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291204 : Forces 13 101 13 [1,3,12,6,0,8,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291205 : Forces 13 101 13 [1,3,0,6,12,8,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step291206 : Forces 13 101 13 [1,3,0,6,0,8,5,10,12,11,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step200976 : Forces 13 101 12 [1,3,0,6,0,8,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step291203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291204⟩, True.intro⟩, step291205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126721 : Forces 13 101 11 [1,3,0,6,0,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step200972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200973⟩, True.intro⟩, step200974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200975⟩, step200976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200977 : Forces 13 101 12 [1,3,0,6,0,8,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200978 : Forces 13 101 12 [1,3,11,6,0,8,5,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step291207 : Forces 13 101 13 [1,3,0,6,11,8,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291208 : Forces 13 101 13 [1,3,12,6,11,8,5,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step291209 : Forces 13 101 13 [1,3,0,6,11,8,5,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291210 : Forces 13 101 13 [1,3,0,6,11,8,5,0,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step200979 : Forces 13 101 12 [1,3,0,6,11,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291209⟩, True.intro⟩, step291210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291211 : Forces 13 101 13 [1,3,0,6,0,8,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291212 : Forces 13 101 13 [1,3,12,6,0,8,5,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step291213 : Forces 13 101 13 [1,3,0,6,12,8,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291214 : Forces 13 101 13 [1,3,0,6,0,8,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step200980 : Forces 13 101 12 [1,3,0,6,0,8,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step291211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291212⟩, True.intro⟩, step291213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291215 : Forces 13 101 13 [1,3,0,6,0,8,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291216 : Forces 13 101 13 [1,3,12,6,0,8,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291217 : Forces 13 101 13 [1,3,0,6,12,8,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step414693 : Forces 13 101 15 [1,3,0,6,0,8,5,12,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414694 : Forces 13 101 15 [1,3,14,6,0,8,5,12,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step414695 : Forces 13 101 15 [1,3,0,6,14,8,5,12,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step370250 : Forces 13 101 14 [1,3,0,6,0,8,5,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step414693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414694⟩, True.intro⟩, step414695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291218 : Forces 13 101 13 [1,3,0,6,0,8,5,12,10,11,7,2] [] Required := by
  refine advance 5 7 ?_ step370250
  decide +kernel

theorem step200981 : Forces 13 101 12 [1,3,0,6,0,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step291215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291216⟩, True.intro⟩, step291217⟩, True.intro⟩, True.intro⟩, step291218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126722 : Forces 13 101 11 [1,3,0,6,0,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step200977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200978⟩, True.intro⟩, step200979⟩, True.intro⟩, True.intro⟩, step200980⟩, True.intro⟩, step200981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200982 : Forces 13 101 12 [1,3,0,6,0,8,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200983 : Forces 13 101 12 [1,3,11,6,0,8,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200984 : Forces 13 101 12 [1,3,0,6,11,8,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step291219 : Forces 13 101 13 [1,3,0,6,0,8,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291220 : Forces 13 101 13 [1,3,12,6,0,8,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step414696 : Forces 13 101 15 [1,3,0,6,12,8,5,11,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414697 : Forces 13 101 15 [1,3,14,6,12,8,5,11,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414698 : Forces 13 101 15 [1,3,0,6,12,8,5,11,14,10,7,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step370251 : Forces 13 101 14 [1,3,0,6,12,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step414696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291221 : Forces 13 101 13 [1,3,0,6,12,8,5,11,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step370251
  decide +kernel

theorem step414699 : Forces 13 101 15 [1,3,0,6,0,8,5,11,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414700 : Forces 13 101 15 [1,3,14,6,0,8,5,11,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414701 : Forces 13 101 15 [1,3,0,6,14,8,5,11,12,10,7,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step370252 : Forces 13 101 14 [1,3,0,6,0,8,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step414699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414700⟩, True.intro⟩, step414701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291222 : Forces 13 101 13 [1,3,0,6,0,8,5,11,12,10,7,2] [] Required := by
  refine advance 5 7 ?_ step370252
  decide +kernel

theorem step200985 : Forces 13 101 12 [1,3,0,6,0,8,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step291219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291220⟩, True.intro⟩, step291221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291223 : Forces 13 101 13 [1,3,0,6,0,8,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291224 : Forces 13 101 13 [1,3,12,6,0,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step414702 : Forces 13 101 15 [1,3,0,6,12,8,5,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414703 : Forces 13 101 15 [1,3,14,6,12,8,5,0,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414704 : Forces 13 101 15 [1,3,0,6,12,8,5,14,11,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step370253 : Forces 13 101 14 [1,3,0,6,12,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step414702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291225 : Forces 13 101 13 [1,3,0,6,12,8,5,0,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step370253
  decide +kernel

theorem step291226 : Forces 13 101 13 [1,3,0,6,0,8,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step200986 : Forces 13 101 12 [1,3,0,6,0,8,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step291223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291224⟩, True.intro⟩, step291225⟩, True.intro⟩, True.intro⟩, step291226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126723 : Forces 13 101 11 [1,3,0,6,0,8,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step200982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200983⟩, True.intro⟩, step200984⟩, True.intro⟩, True.intro⟩, step200985⟩, step200986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69551 : Forces 13 101 10 [1,3,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step126718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126719⟩, True.intro⟩, step126720⟩, True.intro⟩, True.intro⟩, step126721⟩, step126722⟩, step126723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32535 : Forces 13 101 9 [1,3,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69551
  decide +kernel

theorem step126724 : Forces 13 101 11 [1,3,0,6,0,0,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step126725 : Forces 13 101 11 [1,3,10,6,0,0,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step200987 : Forces 13 101 12 [1,3,0,6,10,0,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200988 : Forces 13 101 12 [1,3,11,6,10,0,5,8,0,0,7,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a50252722318a),(1666,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step200989 : Forces 13 101 12 [1,3,0,6,10,11,5,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step291227 : Forces 13 101 13 [1,3,0,6,10,0,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291228 : Forces 13 101 13 [1,3,12,6,10,0,5,8,11,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step414705 : Forces 13 101 15 [1,3,0,6,10,12,5,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414706 : Forces 13 101 15 [1,3,14,6,10,12,5,8,11,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step414707 : Forces 13 101 15 [1,3,0,6,10,12,5,8,11,14,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step370254 : Forces 13 101 14 [1,3,0,6,10,12,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step414705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291229 : Forces 13 101 13 [1,3,0,6,10,12,5,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370254
  decide +kernel

theorem step291230 : Forces 13 101 13 [1,3,0,6,10,0,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200990 : Forces 13 101 12 [1,3,0,6,10,0,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step291227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291228⟩, True.intro⟩, True.intro⟩, step291229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291231 : Forces 13 101 13 [1,3,0,6,10,0,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291232 : Forces 13 101 13 [1,3,12,6,10,0,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step414708 : Forces 13 101 15 [1,3,0,6,10,12,5,8,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414709 : Forces 13 101 15 [1,3,14,6,10,12,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step414710 : Forces 13 101 15 [1,3,0,6,10,12,5,8,14,11,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step370255 : Forces 13 101 14 [1,3,0,6,10,12,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step414708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291233 : Forces 13 101 13 [1,3,0,6,10,12,5,8,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step370255
  decide +kernel

theorem step291234 : Forces 13 101 13 [1,3,0,6,10,0,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200991 : Forces 13 101 12 [1,3,0,6,10,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step291231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291232⟩, True.intro⟩, True.intro⟩, step291233⟩, True.intro⟩, True.intro⟩, step291234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126726 : Forces 13 101 11 [1,3,0,6,10,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step200987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200988⟩, True.intro⟩, True.intro⟩, step200989⟩, True.intro⟩, True.intro⟩, step200990⟩, step200991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200992 : Forces 13 101 12 [1,3,0,6,0,10,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step200993 : Forces 13 101 12 [1,3,11,6,0,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step291235 : Forces 13 101 13 [1,3,0,6,11,10,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291236 : Forces 13 101 13 [1,3,12,6,11,10,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step414711 : Forces 13 101 15 [1,3,0,6,11,10,5,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414712 : Forces 13 101 15 [1,3,14,6,11,10,5,8,12,0,7,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step414713 : Forces 13 101 15 [1,3,0,6,11,10,5,8,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370256 : Forces 13 101 14 [1,3,0,6,11,10,5,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step414711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291237 : Forces 13 101 13 [1,3,0,6,11,10,5,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370256
  decide +kernel

theorem step291238 : Forces 13 101 13 [1,3,0,6,11,10,5,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step200994 : Forces 13 101 12 [1,3,0,6,11,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step291235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291237⟩, step291238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291239 : Forces 13 101 13 [1,3,0,6,0,10,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291240 : Forces 13 101 13 [1,3,12,6,0,10,5,8,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step414714 : Forces 13 101 15 [1,3,0,6,12,10,5,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414715 : Forces 13 101 15 [1,3,14,6,12,10,5,8,11,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step414716 : Forces 13 101 15 [1,3,0,6,12,10,5,8,11,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370257 : Forces 13 101 14 [1,3,0,6,12,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step414714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291241 : Forces 13 101 13 [1,3,0,6,12,10,5,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370257
  decide +kernel

theorem step291242 : Forces 13 101 13 [1,3,0,6,0,10,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step200995 : Forces 13 101 12 [1,3,0,6,0,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step291239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291240⟩, True.intro⟩, step291241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291243 : Forces 13 101 13 [1,3,0,6,0,10,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291244 : Forces 13 101 13 [1,3,12,6,0,10,5,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291245 : Forces 13 101 13 [1,3,0,6,12,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291246 : Forces 13 101 13 [1,3,0,6,0,10,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step200996 : Forces 13 101 12 [1,3,0,6,0,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step291243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291244⟩, True.intro⟩, step291245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126727 : Forces 13 101 11 [1,3,0,6,0,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step200992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200993⟩, True.intro⟩, step200994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200995⟩, step200996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200997 : Forces 13 101 12 [1,3,0,6,0,0,5,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step200998 : Forces 13 101 12 [1,3,11,6,0,0,5,8,10,0,7,2] [] Required := by
  refine priced 10000 [(1667,p 0xc52889a2948),(1666,p 0xc5287962948)] ?_
  decide +kernel

theorem step291247 : Forces 13 101 13 [1,3,0,6,11,0,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291248 : Forces 13 101 13 [1,3,12,6,11,0,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step291249 : Forces 13 101 13 [1,3,0,6,11,12,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step291250 : Forces 13 101 13 [1,3,0,6,11,0,5,8,10,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step200999 : Forces 13 101 12 [1,3,0,6,11,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291248⟩, True.intro⟩, True.intro⟩, step291249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291251 : Forces 13 101 13 [1,3,0,6,0,11,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291252 : Forces 13 101 13 [1,3,12,6,0,11,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step291253 : Forces 13 101 13 [1,3,0,6,12,11,5,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step414717 : Forces 13 101 15 [1,3,0,6,0,11,5,8,10,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414718 : Forces 13 101 15 [1,3,14,6,0,11,5,8,10,12,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414719 : Forces 13 101 15 [1,3,0,6,14,11,5,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step370258 : Forces 13 101 14 [1,3,0,6,0,11,5,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step414717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414718⟩, True.intro⟩, step414719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291254 : Forces 13 101 13 [1,3,0,6,0,11,5,8,10,12,7,2] [] Required := by
  refine advance 6 8 ?_ step370258
  decide +kernel

theorem step201000 : Forces 13 101 12 [1,3,0,6,0,11,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291252⟩, True.intro⟩, step291253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201001 : Forces 13 101 12 [1,3,0,6,0,0,5,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step126728 : Forces 13 101 11 [1,3,0,6,0,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step200997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200998⟩, True.intro⟩, step200999⟩, step201000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201002 : Forces 13 101 12 [1,3,0,6,0,0,5,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step201003 : Forces 13 101 12 [1,3,11,6,0,0,5,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step201004 : Forces 13 101 12 [1,3,0,6,11,0,5,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step291255 : Forces 13 101 13 [1,3,0,6,0,11,5,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291256 : Forces 13 101 13 [1,3,12,6,0,11,5,8,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step414720 : Forces 13 101 15 [1,3,0,6,12,11,5,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414721 : Forces 13 101 15 [1,3,14,6,12,11,5,8,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414722 : Forces 13 101 15 [1,3,0,6,12,11,5,8,14,10,7,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step370259 : Forces 13 101 14 [1,3,0,6,12,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step414720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291257 : Forces 13 101 13 [1,3,0,6,12,11,5,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step370259
  decide +kernel

theorem step414723 : Forces 13 101 15 [1,3,0,6,0,11,5,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414724 : Forces 13 101 15 [1,3,14,6,0,11,5,8,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414725 : Forces 13 101 15 [1,3,0,6,14,11,5,8,12,10,7,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step370260 : Forces 13 101 14 [1,3,0,6,0,11,5,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step414723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414724⟩, True.intro⟩, step414725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291258 : Forces 13 101 13 [1,3,0,6,0,11,5,8,12,10,7,2] [] Required := by
  refine advance 6 8 ?_ step370260
  decide +kernel

theorem step201005 : Forces 13 101 12 [1,3,0,6,0,11,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step291255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291256⟩, True.intro⟩, step291257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201006 : Forces 13 101 12 [1,3,0,6,0,0,5,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126729 : Forces 13 101 11 [1,3,0,6,0,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step201002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201003⟩, True.intro⟩, step201004⟩, step201005⟩, True.intro⟩, True.intro⟩, step201006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69552 : Forces 13 101 10 [1,3,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step126724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126725⟩, True.intro⟩, step126726⟩, step126727⟩, True.intro⟩, True.intro⟩, step126728⟩, step126729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32536 : Forces 13 101 9 [1,3,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69552
  decide +kernel

theorem step126730 : Forces 13 101 11 [1,3,0,6,0,0,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step126731 : Forces 13 101 11 [1,3,10,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step201007 : Forces 13 101 12 [1,3,0,6,10,0,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201008 : Forces 13 101 12 [1,3,11,6,10,0,5,0,8,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step201009 : Forces 13 101 12 [1,3,0,6,10,11,5,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201010 : Forces 13 101 12 [1,3,0,6,10,0,5,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291259 : Forces 13 101 13 [1,3,0,6,10,0,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291260 : Forces 13 101 13 [1,3,12,6,10,0,5,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291261 : Forces 13 101 13 [1,3,0,6,10,12,5,0,8,11,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step291262 : Forces 13 101 13 [1,3,0,6,10,0,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201011 : Forces 13 101 12 [1,3,0,6,10,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step291259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291260⟩, True.intro⟩, True.intro⟩, step291261⟩, True.intro⟩, step291262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126732 : Forces 13 101 11 [1,3,0,6,10,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step201007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201008⟩, True.intro⟩, True.intro⟩, step201009⟩, True.intro⟩, step201010⟩, True.intro⟩, step201011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201012 : Forces 13 101 12 [1,3,0,6,0,10,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step201013 : Forces 13 101 12 [1,3,11,6,0,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step291263 : Forces 13 101 13 [1,3,0,6,11,10,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291264 : Forces 13 101 13 [1,3,12,6,11,10,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291265 : Forces 13 101 13 [1,3,0,6,11,10,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291266 : Forces 13 101 13 [1,3,0,6,11,10,5,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step201014 : Forces 13 101 12 [1,3,0,6,11,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step291263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291265⟩, True.intro⟩, step291266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291267 : Forces 13 101 13 [1,3,0,6,0,10,5,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291268 : Forces 13 101 13 [1,3,12,6,0,10,5,11,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step370261 : Forces 13 101 14 [1,3,0,6,12,10,5,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370262 : Forces 13 101 14 [1,3,13,6,12,10,5,11,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step370263 : Forces 13 101 14 [1,3,0,6,12,10,5,11,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step291269 : Forces 13 101 13 [1,3,0,6,12,10,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step370261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291270 : Forces 13 101 13 [1,3,0,6,0,10,5,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201015 : Forces 13 101 12 [1,3,0,6,0,10,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step291267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291268⟩, True.intro⟩, step291269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291271 : Forces 13 101 13 [1,3,0,6,0,10,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291272 : Forces 13 101 13 [1,3,12,6,0,10,5,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step291273 : Forces 13 101 13 [1,3,0,6,12,10,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291274 : Forces 13 101 13 [1,3,0,6,0,10,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201016 : Forces 13 101 12 [1,3,0,6,0,10,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step291271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291272⟩, True.intro⟩, step291273⟩, True.intro⟩, True.intro⟩, step291274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126733 : Forces 13 101 11 [1,3,0,6,0,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step201012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201013⟩, True.intro⟩, step201014⟩, True.intro⟩, True.intro⟩, step201015⟩, True.intro⟩, step201016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201017 : Forces 13 101 12 [1,3,0,6,0,0,5,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201018 : Forces 13 101 12 [1,3,11,6,0,0,5,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291275 : Forces 13 101 13 [1,3,0,6,11,0,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291276 : Forces 13 101 13 [1,3,12,6,11,0,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step291277 : Forces 13 101 13 [1,3,0,6,11,12,5,10,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step291278 : Forces 13 101 13 [1,3,0,6,11,0,5,10,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step201019 : Forces 13 101 12 [1,3,0,6,11,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step291275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291276⟩, True.intro⟩, True.intro⟩, step291277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291279 : Forces 13 101 13 [1,3,0,6,0,11,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step291280 : Forces 13 101 13 [1,3,12,6,0,11,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step291281 : Forces 13 101 13 [1,3,0,6,12,11,5,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step370264 : Forces 13 101 14 [1,3,0,6,0,11,5,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370265 : Forces 13 101 14 [1,3,13,6,0,11,5,10,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step370266 : Forces 13 101 14 [1,3,0,6,13,11,5,10,8,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step291282 : Forces 13 101 13 [1,3,0,6,0,11,5,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step370264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370265⟩, True.intro⟩, step370266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201020 : Forces 13 101 12 [1,3,0,6,0,11,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step291279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291280⟩, True.intro⟩, step291281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201021 : Forces 13 101 12 [1,3,0,6,0,0,5,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step126734 : Forces 13 101 11 [1,3,0,6,0,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step201017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201018⟩, True.intro⟩, step201019⟩, step201020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201022 : Forces 13 101 12 [1,3,0,6,0,0,5,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201023 : Forces 13 101 12 [1,3,11,6,0,0,5,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step201024 : Forces 13 101 12 [1,3,0,6,11,0,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step291283 : Forces 13 101 13 [1,3,0,6,0,11,5,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291284 : Forces 13 101 13 [1,3,12,6,0,11,5,0,8,10,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step291285 : Forces 13 101 13 [1,3,0,6,12,11,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step291286 : Forces 13 101 13 [1,3,0,6,0,11,5,12,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201025 : Forces 13 101 12 [1,3,0,6,0,11,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step291283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291284⟩, True.intro⟩, step291285⟩, True.intro⟩, True.intro⟩, step291286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201026 : Forces 13 101 12 [1,3,0,6,0,0,5,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126735 : Forces 13 101 11 [1,3,0,6,0,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step201022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201023⟩, True.intro⟩, step201024⟩, step201025⟩, True.intro⟩, step201026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69553 : Forces 13 101 10 [1,3,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step126730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126731⟩, True.intro⟩, step126732⟩, step126733⟩, True.intro⟩, step126734⟩, True.intro⟩, step126735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32537 : Forces 13 101 9 [1,3,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69553
  decide +kernel

theorem step126736 : Forces 13 101 11 [1,3,0,6,0,0,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step126737 : Forces 13 101 11 [1,3,10,6,0,0,5,0,0,8,7,2] [] Required := by
  refine priced 10001 [(1429,p 0x1544841c79a2948),(2857,p 0x55121071e294a)] ?_
  decide +kernel

theorem step201027 : Forces 13 101 12 [1,3,0,6,10,0,5,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201028 : Forces 13 101 12 [1,3,11,6,10,0,5,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step201029 : Forces 13 101 12 [1,3,0,6,10,11,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201030 : Forces 13 101 12 [1,3,0,6,10,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291287 : Forces 13 101 13 [1,3,0,6,10,0,5,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291288 : Forces 13 101 13 [1,3,12,6,10,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291289 : Forces 13 101 13 [1,3,0,6,10,12,5,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291290 : Forces 13 101 13 [1,3,0,6,10,0,5,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201031 : Forces 13 101 12 [1,3,0,6,10,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step291287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291288⟩, True.intro⟩, True.intro⟩, step291289⟩, True.intro⟩, step291290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126738 : Forces 13 101 11 [1,3,0,6,10,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step201027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201028⟩, True.intro⟩, True.intro⟩, step201029⟩, True.intro⟩, step201030⟩, step201031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126739 : Forces 13 101 11 [1,3,0,6,0,10,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126740 : Forces 13 101 11 [1,3,0,6,0,0,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step201032 : Forces 13 101 12 [1,3,0,6,0,0,5,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step201033 : Forces 13 101 12 [1,3,11,6,0,0,5,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step201034 : Forces 13 101 12 [1,3,0,6,11,0,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step291291 : Forces 13 101 13 [1,3,0,6,0,11,5,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291292 : Forces 13 101 13 [1,3,12,6,0,11,5,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291293 : Forces 13 101 13 [1,3,0,6,12,11,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step291294 : Forces 13 101 13 [1,3,0,6,0,11,5,12,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201035 : Forces 13 101 12 [1,3,0,6,0,11,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step291291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291292⟩, True.intro⟩, step291293⟩, True.intro⟩, True.intro⟩, step291294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291295 : Forces 13 101 13 [1,3,0,6,0,0,5,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step291296 : Forces 13 101 13 [1,3,12,6,0,0,5,11,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291297 : Forces 13 101 13 [1,3,0,6,12,0,5,11,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step291298 : Forces 13 101 13 [1,3,0,6,0,12,5,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step201036 : Forces 13 101 12 [1,3,0,6,0,0,5,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step291295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291296⟩, True.intro⟩, step291297⟩, step291298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126741 : Forces 13 101 11 [1,3,0,6,0,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step201032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201033⟩, True.intro⟩, step201034⟩, step201035⟩, True.intro⟩, step201036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69554 : Forces 13 101 10 [1,3,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step126736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126737⟩, True.intro⟩, step126738⟩, step126739⟩, True.intro⟩, step126740⟩, step126741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32538 : Forces 13 101 9 [1,3,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69554
  decide +kernel

theorem step14522 : Forces 13 101 8 [1,3,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step32532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32533⟩, True.intro⟩, step32534⟩, step32535⟩, True.intro⟩, step32536⟩, step32537⟩, step32538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14523 : Forces 13 101 8 [1,3,0,0,6,0,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
