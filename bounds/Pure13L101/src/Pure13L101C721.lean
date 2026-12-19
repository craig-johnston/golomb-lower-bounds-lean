import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31174 : Forces 13 101 9 [1,0,0,6,0,0,4,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step121210 : Forces 13 101 11 [1,8,0,6,0,0,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step281625 : Forces 13 101 13 [1,8,10,6,0,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step281626 : Forces 13 101 13 [1,8,10,6,12,0,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281627 : Forces 13 101 13 [1,8,10,6,0,12,4,7,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step281628 : Forces 13 101 13 [1,8,10,6,0,0,4,7,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281629 : Forces 13 101 13 [1,8,10,6,0,0,4,7,0,12,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x5c94a07962948),(3333,p 0x94a47962948)] ?_
  decide +kernel

theorem step193224 : Forces 13 101 12 [1,8,10,6,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281626⟩, step281627⟩, True.intro⟩, True.intro⟩, step281628⟩, step281629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121211 : Forces 13 101 11 [1,8,10,6,0,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193224
  decide +kernel

theorem step281630 : Forces 13 101 13 [1,8,0,6,10,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364687 : Forces 13 101 14 [1,8,12,6,10,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364688 : Forces 13 101 14 [1,8,12,6,10,13,4,7,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step364689 : Forces 13 101 14 [1,8,12,6,10,0,4,7,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step364690 : Forces 13 101 14 [1,8,12,6,10,0,4,7,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281631 : Forces 13 101 13 [1,8,12,6,10,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364688⟩, True.intro⟩, True.intro⟩, step364689⟩, step364690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281632 : Forces 13 101 13 [1,8,0,6,10,12,4,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281633 : Forces 13 101 13 [1,8,0,6,10,0,4,7,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step364691 : Forces 13 101 14 [1,8,0,6,10,0,4,7,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435747 : Forces 13 101 16 [1,8,13,6,10,0,4,7,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435748 : Forces 13 101 16 [1,8,13,6,10,15,4,7,0,12,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step435749 : Forces 13 101 16 [1,8,13,6,10,0,4,7,15,12,2,3] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step411966 : Forces 13 101 15 [1,8,13,6,10,0,4,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step435747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435748⟩, True.intro⟩, True.intro⟩, step435749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364692 : Forces 13 101 14 [1,8,13,6,10,0,4,7,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411966
  decide +kernel

theorem step364693 : Forces 13 101 14 [1,8,0,6,10,13,4,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364694 : Forces 13 101 14 [1,8,0,6,10,0,4,7,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step281634 : Forces 13 101 13 [1,8,0,6,10,0,4,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step364691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364692⟩, True.intro⟩, True.intro⟩, step364693⟩, True.intro⟩, True.intro⟩, step364694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193225 : Forces 13 101 12 [1,8,0,6,10,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281631⟩, True.intro⟩, True.intro⟩, step281632⟩, True.intro⟩, True.intro⟩, step281633⟩, step281634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121212 : Forces 13 101 11 [1,8,0,6,10,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193225
  decide +kernel

theorem step281635 : Forces 13 101 13 [1,8,0,6,0,10,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step281636 : Forces 13 101 13 [1,8,12,6,0,10,4,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step364695 : Forces 13 101 14 [1,8,0,6,12,10,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364696 : Forces 13 101 14 [1,8,13,6,12,10,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step364697 : Forces 13 101 14 [1,8,0,6,12,10,4,7,13,0,2,3] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e3c718838c2),(625,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step364698 : Forces 13 101 14 [1,8,0,6,12,10,4,7,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281637 : Forces 13 101 13 [1,8,0,6,12,10,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364697⟩, step364698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364699 : Forces 13 101 14 [1,8,0,6,0,10,4,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364700 : Forces 13 101 14 [1,8,13,6,0,10,4,7,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step364701 : Forces 13 101 14 [1,8,0,6,13,10,4,7,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step364702 : Forces 13 101 14 [1,8,0,6,0,10,4,7,12,13,2,3] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step281638 : Forces 13 101 13 [1,8,0,6,0,10,4,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step364699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364700⟩, True.intro⟩, step364701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281639 : Forces 13 101 13 [1,8,0,6,0,10,4,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193226 : Forces 13 101 12 [1,8,0,6,0,10,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281636⟩, True.intro⟩, step281637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281638⟩, step281639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121213 : Forces 13 101 11 [1,8,0,6,0,10,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193226
  decide +kernel

theorem step281640 : Forces 13 101 13 [1,8,0,6,0,0,4,7,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step281641 : Forces 13 101 13 [1,8,12,6,0,0,4,7,10,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step281642 : Forces 13 101 13 [1,8,0,6,12,0,4,7,10,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step364703 : Forces 13 101 14 [1,8,0,6,0,12,4,7,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364704 : Forces 13 101 14 [1,8,13,6,0,12,4,7,10,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step364705 : Forces 13 101 14 [1,8,0,6,13,12,4,7,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step364706 : Forces 13 101 14 [1,8,0,6,0,12,4,7,10,13,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step281643 : Forces 13 101 13 [1,8,0,6,0,12,4,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step364703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364704⟩, True.intro⟩, step364705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281644 : Forces 13 101 13 [1,8,0,6,0,0,4,7,10,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193227 : Forces 13 101 12 [1,8,0,6,0,0,4,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step281640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281641⟩, True.intro⟩, step281642⟩, step281643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121214 : Forces 13 101 11 [1,8,0,6,0,0,4,7,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193227
  decide +kernel

theorem step121215 : Forces 13 101 11 [1,8,0,6,0,0,4,7,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step66047 : Forces 13 101 10 [1,8,0,6,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121211⟩, True.intro⟩, step121212⟩, step121213⟩, True.intro⟩, True.intro⟩, step121214⟩, step121215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31175 : Forces 13 101 9 [1,8,0,6,0,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66047
  decide +kernel

theorem step66048 : Forces 13 101 10 [1,0,8,6,0,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66049 : Forces 13 101 10 [1,9,8,6,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66050 : Forces 13 101 10 [1,0,8,6,9,0,4,7,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step121216 : Forces 13 101 11 [1,0,8,6,0,9,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121217 : Forces 13 101 11 [1,10,8,6,0,9,4,7,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121218 : Forces 13 101 11 [1,0,8,6,10,9,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121219 : Forces 13 101 11 [1,0,8,6,0,9,4,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121220 : Forces 13 101 11 [1,0,8,6,0,9,4,7,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394818a3122082),(1,p 0x14a50a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step66051 : Forces 13 101 10 [1,0,8,6,0,9,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121217⟩, True.intro⟩, True.intro⟩, step121218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121219⟩, step121220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66052 : Forces 13 101 10 [1,0,8,6,0,0,4,7,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66053 : Forces 13 101 10 [1,0,8,6,0,0,4,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31176 : Forces 13 101 9 [1,0,8,6,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step66048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66049⟩, True.intro⟩, True.intro⟩, step66050⟩, step66051⟩, True.intro⟩, True.intro⟩, step66052⟩, step66053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66054 : Forces 13 101 10 [1,0,0,6,8,0,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step281645 : Forces 13 101 13 [1,9,0,6,8,0,4,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364707 : Forces 13 101 14 [1,9,12,6,8,0,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364708 : Forces 13 101 14 [1,9,12,6,8,13,4,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step364709 : Forces 13 101 14 [1,9,12,6,8,0,4,7,13,0,2,3] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262883103986),(285,p 0x19314918a40c51c99062883103186),(286,p 0x19314918a40b51c99062883103186)] ?_
  decide +kernel

theorem step364710 : Forces 13 101 14 [1,9,12,6,8,0,4,7,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281646 : Forces 13 101 13 [1,9,12,6,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364708⟩, True.intro⟩, True.intro⟩, step364709⟩, step364710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281647 : Forces 13 101 13 [1,9,0,6,8,12,4,7,0,0,2,3] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step281648 : Forces 13 101 13 [1,9,0,6,8,0,4,7,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step281649 : Forces 13 101 13 [1,9,0,6,8,0,4,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step193228 : Forces 13 101 12 [1,9,0,6,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step281645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281646⟩, True.intro⟩, True.intro⟩, step281647⟩, True.intro⟩, True.intro⟩, step281648⟩, step281649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121221 : Forces 13 101 11 [1,9,0,6,8,0,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193228
  decide +kernel

theorem step66055 : Forces 13 101 10 [1,9,0,6,8,0,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121221
  decide +kernel

theorem step66056 : Forces 13 101 10 [1,0,9,6,8,0,4,7,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step66057 : Forces 13 101 10 [1,0,0,6,8,9,4,7,0,0,2,3] [] Required := by
  refine priced 9999 [(86,p 0x1964c4a0624e31261892894908a24082),(29,p 0x1964c4a0624e31261292894908a24082),(86,p 0xcb26250312718930949479e3882),(891,p 0x32c92940949c4922082),(431,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66058 : Forces 13 101 10 [1,0,0,6,8,0,4,7,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66059 : Forces 13 101 10 [1,0,0,6,8,0,4,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31177 : Forces 13 101 9 [1,0,0,6,8,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step66054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66055⟩, step66056⟩, True.intro⟩, True.intro⟩, step66057⟩, True.intro⟩, True.intro⟩, step66058⟩, step66059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66060 : Forces 13 101 10 [1,0,0,6,0,8,4,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step364711 : Forces 13 101 14 [1,9,0,6,0,8,4,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step364712 : Forces 13 101 14 [1,9,13,6,0,8,4,7,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step364713 : Forces 13 101 14 [1,9,0,6,13,8,4,7,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step411967 : Forces 13 101 15 [1,9,0,6,0,8,4,7,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411968 : Forces 13 101 15 [1,9,14,6,0,8,4,7,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411969 : Forces 13 101 15 [1,9,0,6,14,8,4,7,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step411970 : Forces 13 101 15 [1,9,0,6,0,8,4,7,13,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step364714 : Forces 13 101 14 [1,9,0,6,0,8,4,7,13,0,2,3] [] Required := by
  refine splitGap ?_ step411967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411968⟩, True.intro⟩, step411969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411971 : Forces 13 101 15 [1,9,0,6,0,8,4,7,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445730 : Forces 13 101 17 [1,9,14,6,0,8,4,7,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step445731 : Forces 13 101 17 [1,9,14,6,16,8,4,7,0,13,2,3] [] Required := by
  refine collision 0 3 4 6 24 ?_
  decide +kernel

theorem step445732 : Forces 13 101 17 [1,9,14,6,0,8,4,7,16,13,2,3] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step435750 : Forces 13 101 16 [1,9,14,6,0,8,4,7,0,13,2,3] [] Required := by
  refine splitGap ?_ step445730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411972 : Forces 13 101 15 [1,9,14,6,0,8,4,7,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435750
  decide +kernel

theorem step445733 : Forces 13 101 17 [1,9,0,6,14,8,4,7,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445734 : Forces 13 101 17 [1,9,16,6,14,8,4,7,0,13,2,3] [] Required := by
  refine collision 0 3 4 7 26 ?_
  decide +kernel

theorem step445735 : Forces 13 101 17 [1,9,0,6,14,8,4,7,16,13,2,3] [] Required := by
  refine priced 7 [(1,p 0x2c418820c2)] ?_
  decide +kernel

theorem step435751 : Forces 13 101 16 [1,9,0,6,14,8,4,7,0,13,2,3] [] Required := by
  refine splitGap ?_ step445733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411973 : Forces 13 101 15 [1,9,0,6,14,8,4,7,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435751
  decide +kernel

theorem step411974 : Forces 13 101 15 [1,9,0,6,0,8,4,7,14,13,2,3] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step364715 : Forces 13 101 14 [1,9,0,6,0,8,4,7,0,13,2,3] [] Required := by
  refine splitGap ?_ step411971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411972⟩, True.intro⟩, step411973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281650 : Forces 13 101 13 [1,9,0,6,0,8,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step364711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364712⟩, True.intro⟩, step364713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364714⟩, step364715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193229 : Forces 13 101 12 [1,9,0,6,0,8,4,7,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281650
  decide +kernel

theorem step121222 : Forces 13 101 11 [1,9,0,6,0,8,4,7,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step193229
  decide +kernel

theorem step66061 : Forces 13 101 10 [1,9,0,6,0,8,4,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121222
  decide +kernel

theorem step121223 : Forces 13 101 11 [1,0,9,6,0,8,4,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121224 : Forces 13 101 11 [1,10,9,6,0,8,4,7,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step121225 : Forces 13 101 11 [1,0,9,6,10,8,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121226 : Forces 13 101 11 [1,0,9,6,0,8,4,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121227 : Forces 13 101 11 [1,0,9,6,0,8,4,7,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66062 : Forces 13 101 10 [1,0,9,6,0,8,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step121223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121224⟩, True.intro⟩, True.intro⟩, step121225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121226⟩, step121227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66063 : Forces 13 101 10 [1,0,0,6,9,8,4,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66064 : Forces 13 101 10 [1,0,0,6,0,8,4,7,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66065 : Forces 13 101 10 [1,0,0,6,0,8,4,7,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31178 : Forces 13 101 9 [1,0,0,6,0,8,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step66060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66061⟩, step66062⟩, True.intro⟩, step66063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66064⟩, step66065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31179 : Forces 13 101 9 [1,0,0,6,0,0,4,7,8,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step31180 : Forces 13 101 9 [1,0,0,6,0,0,4,7,0,8,2,3] [] Required := by
  refine priced 40 [(2,p 0x1931281893934482905922082),(6,p 0x12948f2c529048a1082),(2,p 0x12948d2c529048a1082),(5,p 0x4a5234529448a1082),(1,p 0x12948d14a50a1082)] ?_
  decide +kernel

theorem step14174 : Forces 13 101 8 [1,0,0,6,0,0,4,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step31174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31175⟩, step31176⟩, True.intro⟩, step31177⟩, step31178⟩, True.intro⟩, True.intro⟩, step31179⟩, step31180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31181 : Forces 13 101 9 [1,0,0,6,0,0,4,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step121228 : Forces 13 101 11 [1,8,0,6,0,0,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193230 : Forces 13 101 12 [1,8,10,6,0,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step281651 : Forces 13 101 13 [1,8,10,6,11,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281652 : Forces 13 101 13 [1,8,10,6,11,12,4,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step281653 : Forces 13 101 13 [1,8,10,6,11,0,4,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281654 : Forces 13 101 13 [1,8,10,6,11,0,4,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193231 : Forces 13 101 12 [1,8,10,6,11,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281652⟩, True.intro⟩, step281653⟩, True.intro⟩, step281654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281655 : Forces 13 101 13 [1,8,10,6,0,11,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281656 : Forces 13 101 13 [1,8,10,6,12,11,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281657 : Forces 13 101 13 [1,8,10,6,0,11,4,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281658 : Forces 13 101 13 [1,8,10,6,0,11,4,0,7,12,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step193232 : Forces 13 101 12 [1,8,10,6,0,11,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281656⟩, True.intro⟩, True.intro⟩, step281657⟩, True.intro⟩, step281658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193233 : Forces 13 101 12 [1,8,10,6,0,0,4,11,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step193234 : Forces 13 101 12 [1,8,10,6,0,0,4,0,7,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121229 : Forces 13 101 11 [1,8,10,6,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193231⟩, step193232⟩, True.intro⟩, step193233⟩, True.intro⟩, step193234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193235 : Forces 13 101 12 [1,8,0,6,10,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281659 : Forces 13 101 13 [1,8,11,6,10,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281660 : Forces 13 101 13 [1,8,11,6,10,12,4,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281661 : Forces 13 101 13 [1,8,11,6,10,0,4,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281662 : Forces 13 101 13 [1,8,11,6,10,0,4,0,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193236 : Forces 13 101 12 [1,8,11,6,10,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281660⟩, True.intro⟩, step281661⟩, True.intro⟩, step281662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281663 : Forces 13 101 13 [1,8,0,6,10,11,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281664 : Forces 13 101 13 [1,8,12,6,10,11,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step281665 : Forces 13 101 13 [1,8,0,6,10,11,4,12,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step281666 : Forces 13 101 13 [1,8,0,6,10,11,4,0,7,12,2,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step193237 : Forces 13 101 12 [1,8,0,6,10,11,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281665⟩, True.intro⟩, step281666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281667 : Forces 13 101 13 [1,8,0,6,10,0,4,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281668 : Forces 13 101 13 [1,8,12,6,10,0,4,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step281669 : Forces 13 101 13 [1,8,0,6,10,12,4,11,7,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step281670 : Forces 13 101 13 [1,8,0,6,10,0,4,11,7,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193238 : Forces 13 101 12 [1,8,0,6,10,0,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step281667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281668⟩, True.intro⟩, True.intro⟩, step281669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193239 : Forces 13 101 12 [1,8,0,6,10,0,4,0,7,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121230 : Forces 13 101 11 [1,8,0,6,10,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193236⟩, True.intro⟩, True.intro⟩, step193237⟩, True.intro⟩, step193238⟩, True.intro⟩, step193239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193240 : Forces 13 101 12 [1,8,0,6,0,10,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281671 : Forces 13 101 13 [1,8,11,6,0,10,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281672 : Forces 13 101 13 [1,8,11,6,12,10,4,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step281673 : Forces 13 101 13 [1,8,11,6,0,10,4,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281674 : Forces 13 101 13 [1,8,11,6,0,10,4,0,7,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step193241 : Forces 13 101 12 [1,8,11,6,0,10,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281672⟩, True.intro⟩, True.intro⟩, step281673⟩, True.intro⟩, step281674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281675 : Forces 13 101 13 [1,8,0,6,11,10,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281676 : Forces 13 101 13 [1,8,12,6,11,10,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step281677 : Forces 13 101 13 [1,8,0,6,11,10,4,12,7,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step281678 : Forces 13 101 13 [1,8,0,6,11,10,4,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193242 : Forces 13 101 12 [1,8,0,6,11,10,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281677⟩, True.intro⟩, step281678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281679 : Forces 13 101 13 [1,8,0,6,0,10,4,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281680 : Forces 13 101 13 [1,8,12,6,0,10,4,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step281681 : Forces 13 101 13 [1,8,0,6,12,10,4,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step281682 : Forces 13 101 13 [1,8,0,6,0,10,4,11,7,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193243 : Forces 13 101 12 [1,8,0,6,0,10,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step281679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281680⟩, True.intro⟩, step281681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281683 : Forces 13 101 13 [1,8,0,6,0,10,4,0,7,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step281684 : Forces 13 101 13 [1,8,12,6,0,10,4,0,7,11,2,3] [] Required := by
  refine collision 1 3 8 11 20 ?_
  decide +kernel

theorem step281685 : Forces 13 101 13 [1,8,0,6,12,10,4,0,7,11,2,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step281686 : Forces 13 101 13 [1,8,0,6,0,10,4,12,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step193244 : Forces 13 101 12 [1,8,0,6,0,10,4,0,7,11,2,3] [] Required := by
  refine splitGap ?_ step281683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281684⟩, True.intro⟩, step281685⟩, True.intro⟩, True.intro⟩, step281686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121231 : Forces 13 101 11 [1,8,0,6,0,10,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193241⟩, True.intro⟩, step193242⟩, True.intro⟩, True.intro⟩, step193243⟩, True.intro⟩, step193244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193245 : Forces 13 101 12 [1,8,0,6,0,0,4,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step193246 : Forces 13 101 12 [1,8,11,6,0,0,4,10,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step193247 : Forces 13 101 12 [1,8,0,6,11,0,4,10,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step281687 : Forces 13 101 13 [1,8,0,6,0,11,4,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281688 : Forces 13 101 13 [1,8,12,6,0,11,4,10,7,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step281689 : Forces 13 101 13 [1,8,0,6,12,11,4,10,7,0,2,3] [] Required := by
  refine priced 9996 [(417,p 0xc98a48c520628e3c518828c2),(416,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step281690 : Forces 13 101 13 [1,8,0,6,0,11,4,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193248 : Forces 13 101 12 [1,8,0,6,0,11,4,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step281687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281688⟩, True.intro⟩, step281689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193249 : Forces 13 101 12 [1,8,0,6,0,0,4,10,7,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121232 : Forces 13 101 11 [1,8,0,6,0,0,4,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step193245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193246⟩, True.intro⟩, step193247⟩, step193248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193250 : Forces 13 101 12 [1,8,0,6,0,0,4,0,7,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step193251 : Forces 13 101 12 [1,8,11,6,0,0,4,0,7,10,2,3] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step193252 : Forces 13 101 12 [1,8,0,6,11,0,4,0,7,10,2,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step193253 : Forces 13 101 12 [1,8,0,6,0,11,4,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193254 : Forces 13 101 12 [1,8,0,6,0,0,4,11,7,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step121233 : Forces 13 101 11 [1,8,0,6,0,0,4,0,7,10,2,3] [] Required := by
  refine splitGap ?_ step193250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193251⟩, True.intro⟩, step193252⟩, step193253⟩, True.intro⟩, step193254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66066 : Forces 13 101 10 [1,8,0,6,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121229⟩, True.intro⟩, step121230⟩, step121231⟩, True.intro⟩, step121232⟩, True.intro⟩, step121233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31182 : Forces 13 101 9 [1,8,0,6,0,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66066
  decide +kernel

theorem step66067 : Forces 13 101 10 [1,0,8,6,0,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step193255 : Forces 13 101 12 [1,9,8,6,0,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step193256 : Forces 13 101 12 [1,9,8,6,11,0,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193257 : Forces 13 101 12 [1,9,8,6,0,11,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x3262924c941c4a0c3c52902946)] ?_
  decide +kernel

theorem step193258 : Forces 13 101 12 [1,9,8,6,0,0,4,11,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step193259 : Forces 13 101 12 [1,9,8,6,0,0,4,0,7,11,2,3] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step121234 : Forces 13 101 11 [1,9,8,6,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193256⟩, step193257⟩, True.intro⟩, step193258⟩, True.intro⟩, step193259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66068 : Forces 13 101 10 [1,9,8,6,0,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121234
  decide +kernel

theorem step66069 : Forces 13 101 10 [1,0,8,6,9,0,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66070 : Forces 13 101 10 [1,0,8,6,0,9,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step121235 : Forces 13 101 11 [1,0,8,6,0,0,4,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step281691 : Forces 13 101 13 [1,10,8,6,0,0,4,9,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step281692 : Forces 13 101 13 [1,10,8,6,12,0,4,9,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281693 : Forces 13 101 13 [1,10,8,6,0,12,4,9,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step281694 : Forces 13 101 13 [1,10,8,6,0,0,4,9,7,12,2,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step193260 : Forces 13 101 12 [1,10,8,6,0,0,4,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step281691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281692⟩, step281693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121236 : Forces 13 101 11 [1,10,8,6,0,0,4,9,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step193260
  decide +kernel

theorem step121237 : Forces 13 101 11 [1,0,8,6,10,0,4,9,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step121238 : Forces 13 101 11 [1,0,8,6,0,10,4,9,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step121239 : Forces 13 101 11 [1,0,8,6,0,0,4,9,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step66071 : Forces 13 101 10 [1,0,8,6,0,0,4,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step121235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121236⟩, True.intro⟩, True.intro⟩, step121237⟩, step121238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66072 : Forces 13 101 10 [1,0,8,6,0,0,4,0,7,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31183 : Forces 13 101 9 [1,0,8,6,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66068⟩, True.intro⟩, True.intro⟩, step66069⟩, step66070⟩, True.intro⟩, step66071⟩, True.intro⟩, step66072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66073 : Forces 13 101 10 [1,0,0,6,8,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193261 : Forces 13 101 12 [1,9,0,6,8,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193262 : Forces 13 101 12 [1,9,11,6,8,0,4,0,7,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step193263 : Forces 13 101 12 [1,9,0,6,8,11,4,0,7,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a499310712830941442083c518828c2),(778,p 0x3262924c941c420c2c418820c2),(222,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193264 : Forces 13 101 12 [1,9,0,6,8,0,4,11,7,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step281695 : Forces 13 101 13 [1,9,0,6,8,0,4,0,7,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281696 : Forces 13 101 13 [1,9,12,6,8,0,4,0,7,11,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step281697 : Forces 13 101 13 [1,9,0,6,8,12,4,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281698 : Forces 13 101 13 [1,9,0,6,8,0,4,12,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step193265 : Forces 13 101 12 [1,9,0,6,8,0,4,0,7,11,2,3] [] Required := by
  refine splitGap ?_ step281695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281696⟩, True.intro⟩, True.intro⟩, step281697⟩, True.intro⟩, step281698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121240 : Forces 13 101 11 [1,9,0,6,8,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193262⟩, True.intro⟩, True.intro⟩, step193263⟩, True.intro⟩, step193264⟩, True.intro⟩, step193265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66074 : Forces 13 101 10 [1,9,0,6,8,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121240
  decide +kernel

theorem step66075 : Forces 13 101 10 [1,0,9,6,8,0,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66076 : Forces 13 101 10 [1,0,0,6,8,9,4,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66077 : Forces 13 101 10 [1,0,0,6,8,0,4,9,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66078 : Forces 13 101 10 [1,0,0,6,8,0,4,0,7,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31184 : Forces 13 101 9 [1,0,0,6,8,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66074⟩, step66075⟩, True.intro⟩, True.intro⟩, step66076⟩, True.intro⟩, step66077⟩, True.intro⟩, step66078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31185 : Forces 13 101 9 [1,0,0,6,0,8,4,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31186 : Forces 13 101 9 [1,0,0,6,0,0,4,8,7,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31187 : Forces 13 101 9 [1,0,0,6,0,0,4,0,7,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14175 : Forces 13 101 8 [1,0,0,6,0,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step31181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31182⟩, step31183⟩, True.intro⟩, step31184⟩, step31185⟩, True.intro⟩, step31186⟩, True.intro⟩, step31187⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
