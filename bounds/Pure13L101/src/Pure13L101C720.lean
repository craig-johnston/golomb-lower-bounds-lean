import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31153 : Forces 13 101 9 [1,0,7,6,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step31154 : Forces 13 101 9 [1,8,7,6,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step31155 : Forces 13 101 9 [1,0,7,6,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step66003 : Forces 13 101 10 [1,0,7,6,0,8,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step66004 : Forces 13 101 10 [1,9,7,6,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step66005 : Forces 13 101 10 [1,0,7,6,9,8,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step66006 : Forces 13 101 10 [1,0,7,6,0,8,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step66007 : Forces 13 101 10 [1,0,7,6,0,8,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66008 : Forces 13 101 10 [1,0,7,6,0,8,4,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step31156 : Forces 13 101 9 [1,0,7,6,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66004⟩, True.intro⟩, True.intro⟩, step66005⟩, True.intro⟩, True.intro⟩, step66006⟩, step66007⟩, step66008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66009 : Forces 13 101 10 [1,0,7,6,0,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66010 : Forces 13 101 10 [1,9,7,6,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step66011 : Forces 13 101 10 [1,0,7,6,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step66012 : Forces 13 101 10 [1,0,7,6,0,9,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step66013 : Forces 13 101 10 [1,0,7,6,0,0,4,8,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66014 : Forces 13 101 10 [1,0,7,6,0,0,4,8,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31157 : Forces 13 101 9 [1,0,7,6,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66010⟩, True.intro⟩, True.intro⟩, step66011⟩, step66012⟩, True.intro⟩, True.intro⟩, step66013⟩, step66014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66015 : Forces 13 101 10 [1,0,7,6,0,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step66016 : Forces 13 101 10 [1,9,7,6,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step66017 : Forces 13 101 10 [1,0,7,6,9,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66018 : Forces 13 101 10 [1,0,7,6,0,9,4,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step66019 : Forces 13 101 10 [1,0,7,6,0,0,4,9,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step66020 : Forces 13 101 10 [1,0,7,6,0,0,4,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e294814a3122082),(1,p 0x4c941c89e294814a30e1882)] ?_
  decide +kernel

theorem step31158 : Forces 13 101 9 [1,0,7,6,0,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66016⟩, True.intro⟩, True.intro⟩, step66017⟩, step66018⟩, True.intro⟩, step66019⟩, True.intro⟩, step66020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31159 : Forces 13 101 9 [1,0,7,6,0,0,4,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14171 : Forces 13 101 8 [1,0,7,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31154⟩, True.intro⟩, True.intro⟩, step31155⟩, step31156⟩, True.intro⟩, step31157⟩, step31158⟩, step31159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31160 : Forces 13 101 9 [1,0,0,6,7,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step121185 : Forces 13 101 11 [1,8,0,6,7,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step121186 : Forces 13 101 11 [1,8,10,6,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step193190 : Forces 13 101 12 [1,8,0,6,7,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step193191 : Forces 13 101 12 [1,8,11,6,7,10,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step193192 : Forces 13 101 12 [1,8,0,6,7,10,4,11,0,0,2,3] [] Required := by
  refine priced 9995 [(235,p 0xcb2625031271693094944a483c618830c2),(941,p 0x196494a04a4e2c418820c2),(353,p 0x6494a418c6)] ?_
  decide +kernel

theorem step281587 : Forces 13 101 13 [1,8,0,6,7,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281588 : Forces 13 101 13 [1,8,12,6,7,10,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step281589 : Forces 13 101 13 [1,8,0,6,7,10,4,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step281590 : Forces 13 101 13 [1,8,0,6,7,10,4,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193193 : Forces 13 101 12 [1,8,0,6,7,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281589⟩, True.intro⟩, step281590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193194 : Forces 13 101 12 [1,8,0,6,7,10,4,0,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121187 : Forces 13 101 11 [1,8,0,6,7,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step193190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193192⟩, step193193⟩, step193194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193195 : Forces 13 101 12 [1,8,0,6,7,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193196 : Forces 13 101 12 [1,8,11,6,7,0,4,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step281591 : Forces 13 101 13 [1,8,0,6,7,11,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281592 : Forces 13 101 13 [1,8,12,6,7,11,4,10,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step281593 : Forces 13 101 13 [1,8,0,6,7,11,4,10,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step281594 : Forces 13 101 13 [1,8,0,6,7,11,4,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193197 : Forces 13 101 12 [1,8,0,6,7,11,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281593⟩, step281594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281595 : Forces 13 101 13 [1,8,0,6,7,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281596 : Forces 13 101 13 [1,8,12,6,7,0,4,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step281597 : Forces 13 101 13 [1,8,0,6,7,12,4,10,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step281598 : Forces 13 101 13 [1,8,0,6,7,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193198 : Forces 13 101 12 [1,8,0,6,7,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281596⟩, True.intro⟩, True.intro⟩, step281597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193199 : Forces 13 101 12 [1,8,0,6,7,0,4,10,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121188 : Forces 13 101 11 [1,8,0,6,7,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step193195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193196⟩, True.intro⟩, True.intro⟩, step193197⟩, True.intro⟩, True.intro⟩, step193198⟩, step193199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193200 : Forces 13 101 12 [1,8,0,6,7,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193201 : Forces 13 101 12 [1,8,11,6,7,0,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step281599 : Forces 13 101 13 [1,8,0,6,7,11,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281600 : Forces 13 101 13 [1,8,12,6,7,11,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step281601 : Forces 13 101 13 [1,8,0,6,7,11,4,12,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step281602 : Forces 13 101 13 [1,8,0,6,7,11,4,0,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step193202 : Forces 13 101 12 [1,8,0,6,7,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281601⟩, True.intro⟩, step281602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281603 : Forces 13 101 13 [1,8,0,6,7,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281604 : Forces 13 101 13 [1,8,12,6,7,0,4,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step281605 : Forces 13 101 13 [1,8,0,6,7,12,4,11,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step281606 : Forces 13 101 13 [1,8,0,6,7,0,4,11,10,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step193203 : Forces 13 101 12 [1,8,0,6,7,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281604⟩, True.intro⟩, True.intro⟩, step281605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193204 : Forces 13 101 12 [1,8,0,6,7,0,4,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121189 : Forces 13 101 11 [1,8,0,6,7,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step193200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193201⟩, True.intro⟩, True.intro⟩, step193202⟩, True.intro⟩, step193203⟩, True.intro⟩, step193204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193205 : Forces 13 101 12 [1,8,0,6,7,0,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193206 : Forces 13 101 12 [1,8,11,6,7,0,4,0,0,10,2,3] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step193207 : Forces 13 101 12 [1,8,0,6,7,11,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step193208 : Forces 13 101 12 [1,8,0,6,7,0,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step411949 : Forces 13 101 15 [1,8,0,6,7,0,4,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step411950 : Forces 13 101 15 [1,8,14,6,7,0,4,0,11,10,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step411951 : Forces 13 101 15 [1,8,0,6,7,14,4,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step445718 : Forces 13 101 17 [1,8,0,6,7,0,4,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445719 : Forces 13 101 17 [1,8,16,6,7,0,4,14,11,10,2,3] [] Required := by
  refine collision 1 5 7 11 37 ?_
  decide +kernel

theorem step445720 : Forces 13 101 17 [1,8,0,6,7,16,4,14,11,10,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step435737 : Forces 13 101 16 [1,8,0,6,7,0,4,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445719⟩, True.intro⟩, True.intro⟩, step445720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411952 : Forces 13 101 15 [1,8,0,6,7,0,4,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435737
  decide +kernel

theorem step364652 : Forces 13 101 14 [1,8,0,6,7,0,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step411949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411950⟩, True.intro⟩, True.intro⟩, step411951⟩, True.intro⟩, step411952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281607 : Forces 13 101 13 [1,8,0,6,7,0,4,0,11,10,2,3] [] Required := by
  refine advance 3 5 ?_ step364652
  decide +kernel

theorem step193209 : Forces 13 101 12 [1,8,0,6,7,0,4,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281607
  decide +kernel

theorem step121190 : Forces 13 101 11 [1,8,0,6,7,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step193205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193206⟩, True.intro⟩, True.intro⟩, step193207⟩, True.intro⟩, step193208⟩, step193209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66021 : Forces 13 101 10 [1,8,0,6,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121186⟩, True.intro⟩, True.intro⟩, step121187⟩, True.intro⟩, step121188⟩, step121189⟩, step121190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31161 : Forces 13 101 9 [1,8,0,6,7,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66021
  decide +kernel

theorem step31162 : Forces 13 101 9 [1,0,8,6,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x32cb2620e44831439881cc3162882),(833,p 0x19653250722398a1cc4162882)] ?_
  decide +kernel

theorem step31163 : Forces 13 101 9 [1,0,0,6,7,8,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step66022 : Forces 13 101 10 [1,0,0,6,7,0,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step193210 : Forces 13 101 12 [1,9,0,6,7,0,4,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step411953 : Forces 13 101 15 [1,9,11,6,7,0,4,8,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step411954 : Forces 13 101 15 [1,9,11,6,7,14,4,8,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step411955 : Forces 13 101 15 [1,9,11,6,7,0,4,8,14,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step435738 : Forces 13 101 16 [1,9,11,6,7,0,4,8,0,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435739 : Forces 13 101 16 [1,9,11,6,7,15,4,8,0,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step435740 : Forces 13 101 16 [1,9,11,6,7,0,4,8,15,14,2,3] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step411956 : Forces 13 101 15 [1,9,11,6,7,0,4,8,0,14,2,3] [] Required := by
  refine splitGap ?_ step435738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435739⟩, True.intro⟩, True.intro⟩, step435740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364653 : Forces 13 101 14 [1,9,11,6,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step411953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411954⟩, True.intro⟩, True.intro⟩, step411955⟩, step411956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281608 : Forces 13 101 13 [1,9,11,6,7,0,4,8,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step364653
  decide +kernel

theorem step193211 : Forces 13 101 12 [1,9,11,6,7,0,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281608
  decide +kernel

theorem step193212 : Forces 13 101 12 [1,9,0,6,7,11,4,8,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step193213 : Forces 13 101 12 [1,9,0,6,7,0,4,8,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step193214 : Forces 13 101 12 [1,9,0,6,7,0,4,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121191 : Forces 13 101 11 [1,9,0,6,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step193210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193211⟩, True.intro⟩, True.intro⟩, step193212⟩, True.intro⟩, True.intro⟩, step193213⟩, step193214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66023 : Forces 13 101 10 [1,9,0,6,7,0,4,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121191
  decide +kernel

theorem step66024 : Forces 13 101 10 [1,0,9,6,7,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb24a50252722398a18c4162882),(416,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step66025 : Forces 13 101 10 [1,0,0,6,7,9,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step66026 : Forces 13 101 10 [1,0,0,6,7,0,4,8,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66027 : Forces 13 101 10 [1,0,0,6,7,0,4,8,0,9,2,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c89062873106962882),(1429,p 0x4a5234631438a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step31164 : Forces 13 101 9 [1,0,0,6,7,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66023⟩, step66024⟩, True.intro⟩, True.intro⟩, step66025⟩, True.intro⟩, True.intro⟩, step66026⟩, step66027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66028 : Forces 13 101 10 [1,0,0,6,7,0,4,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193215 : Forces 13 101 12 [1,9,0,6,7,0,4,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step193216 : Forces 13 101 12 [1,9,11,6,7,0,4,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step193217 : Forces 13 101 12 [1,9,0,6,7,11,4,0,8,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a499310712830941442083c518828c2),(778,p 0x3262924c941c420c2c418820c2),(222,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193218 : Forces 13 101 12 [1,9,0,6,7,0,4,11,8,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step193219 : Forces 13 101 12 [1,9,0,6,7,0,4,0,8,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121192 : Forces 13 101 11 [1,9,0,6,7,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step193215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193216⟩, True.intro⟩, True.intro⟩, step193217⟩, True.intro⟩, step193218⟩, True.intro⟩, step193219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66029 : Forces 13 101 10 [1,9,0,6,7,0,4,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121192
  decide +kernel

theorem step66030 : Forces 13 101 10 [1,0,9,6,7,0,4,0,8,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66031 : Forces 13 101 10 [1,0,0,6,7,9,4,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step66032 : Forces 13 101 10 [1,0,0,6,7,0,4,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step66033 : Forces 13 101 10 [1,0,0,6,7,0,4,0,8,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step31165 : Forces 13 101 9 [1,0,0,6,7,0,4,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step66028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66029⟩, step66030⟩, True.intro⟩, True.intro⟩, step66031⟩, True.intro⟩, step66032⟩, True.intro⟩, step66033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31166 : Forces 13 101 9 [1,0,0,6,7,0,4,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14172 : Forces 13 101 8 [1,0,0,6,7,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31161⟩, step31162⟩, True.intro⟩, True.intro⟩, step31163⟩, True.intro⟩, step31164⟩, step31165⟩, step31166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31167 : Forces 13 101 9 [1,0,0,6,0,7,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step121193 : Forces 13 101 11 [1,8,0,6,0,7,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step281609 : Forces 13 101 13 [1,8,10,6,0,7,4,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step281610 : Forces 13 101 13 [1,8,10,6,12,7,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step281611 : Forces 13 101 13 [1,8,10,6,0,7,4,12,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step364654 : Forces 13 101 14 [1,8,10,6,0,7,4,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364655 : Forces 13 101 14 [1,8,10,6,13,7,4,0,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step364656 : Forces 13 101 14 [1,8,10,6,0,7,4,13,12,0,2,3] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step364657 : Forces 13 101 14 [1,8,10,6,0,7,4,0,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step281612 : Forces 13 101 13 [1,8,10,6,0,7,4,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step364654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364655⟩, True.intro⟩, True.intro⟩, step364656⟩, True.intro⟩, step364657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281613 : Forces 13 101 13 [1,8,10,6,0,7,4,0,0,12,2,3] [] Required := by
  refine priced 10 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step193220 : Forces 13 101 12 [1,8,10,6,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step281609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281610⟩, True.intro⟩, True.intro⟩, step281611⟩, step281612⟩, step281613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121194 : Forces 13 101 11 [1,8,10,6,0,7,4,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193220
  decide +kernel

theorem step121195 : Forces 13 101 11 [1,8,0,6,10,7,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(952,p 0xcb29928389418420a2c418820c2),(477,p 0x6594c941c420c24418820c2),(476,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step281614 : Forces 13 101 13 [1,8,0,6,0,7,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step281615 : Forces 13 101 13 [1,8,12,6,0,7,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step364658 : Forces 13 101 14 [1,8,0,6,12,7,4,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364659 : Forces 13 101 14 [1,8,13,6,12,7,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step364660 : Forces 13 101 14 [1,8,0,6,12,7,4,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364661 : Forces 13 101 14 [1,8,0,6,12,7,4,10,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281616 : Forces 13 101 13 [1,8,0,6,12,7,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step364658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364660⟩, step364661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364662 : Forces 13 101 14 [1,8,0,6,0,7,4,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364663 : Forces 13 101 14 [1,8,13,6,0,7,4,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step364664 : Forces 13 101 14 [1,8,0,6,13,7,4,10,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step445721 : Forces 13 101 17 [1,8,0,6,0,7,4,10,12,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445722 : Forces 13 101 17 [1,8,16,6,0,7,4,10,12,13,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step445723 : Forces 13 101 17 [1,8,0,6,16,7,4,10,12,13,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step435741 : Forces 13 101 16 [1,8,0,6,0,7,4,10,12,13,2,3] [] Required := by
  refine splitGap ?_ step445721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445722⟩, True.intro⟩, step445723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411957 : Forces 13 101 15 [1,8,0,6,0,7,4,10,12,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435741
  decide +kernel

theorem step364665 : Forces 13 101 14 [1,8,0,6,0,7,4,10,12,13,2,3] [] Required := by
  refine advance 6 8 ?_ step411957
  decide +kernel

theorem step281617 : Forces 13 101 13 [1,8,0,6,0,7,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step364662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364663⟩, True.intro⟩, step364664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281618 : Forces 13 101 13 [1,8,0,6,0,7,4,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193221 : Forces 13 101 12 [1,8,0,6,0,7,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281615⟩, True.intro⟩, step281616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281617⟩, step281618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121196 : Forces 13 101 11 [1,8,0,6,0,7,4,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193221
  decide +kernel

theorem step281619 : Forces 13 101 13 [1,8,0,6,0,7,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364666 : Forces 13 101 14 [1,8,12,6,0,7,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364667 : Forces 13 101 14 [1,8,12,6,13,7,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step364668 : Forces 13 101 14 [1,8,12,6,0,7,4,13,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step364669 : Forces 13 101 14 [1,8,12,6,0,7,4,0,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281620 : Forces 13 101 13 [1,8,12,6,0,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364667⟩, True.intro⟩, True.intro⟩, step364668⟩, True.intro⟩, step364669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364670 : Forces 13 101 14 [1,8,0,6,12,7,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364671 : Forces 13 101 14 [1,8,13,6,12,7,4,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step364672 : Forces 13 101 14 [1,8,0,6,12,7,4,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364673 : Forces 13 101 14 [1,8,0,6,12,7,4,0,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281621 : Forces 13 101 13 [1,8,0,6,12,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364672⟩, True.intro⟩, step364673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364674 : Forces 13 101 14 [1,8,0,6,0,7,4,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364675 : Forces 13 101 14 [1,8,13,6,0,7,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step364676 : Forces 13 101 14 [1,8,0,6,13,7,4,12,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step364677 : Forces 13 101 14 [1,8,0,6,0,7,4,12,10,13,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step281622 : Forces 13 101 13 [1,8,0,6,0,7,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step364674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364675⟩, True.intro⟩, step364676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364678 : Forces 13 101 14 [1,8,0,6,0,7,4,0,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364679 : Forces 13 101 14 [1,8,13,6,0,7,4,0,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step364680 : Forces 13 101 14 [1,8,0,6,13,7,4,0,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step364681 : Forces 13 101 14 [1,8,0,6,0,7,4,13,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step281623 : Forces 13 101 13 [1,8,0,6,0,7,4,0,10,12,2,3] [] Required := by
  refine splitGap ?_ step364678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364679⟩, True.intro⟩, step364680⟩, True.intro⟩, True.intro⟩, step364681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193222 : Forces 13 101 12 [1,8,0,6,0,7,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281620⟩, True.intro⟩, step281621⟩, True.intro⟩, True.intro⟩, step281622⟩, True.intro⟩, step281623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121197 : Forces 13 101 11 [1,8,0,6,0,7,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193222
  decide +kernel

theorem step121198 : Forces 13 101 11 [1,8,0,6,0,7,4,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e394824418820c2),(1428,p 0x26890838529418c6)] ?_
  decide +kernel

theorem step66034 : Forces 13 101 10 [1,8,0,6,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step121193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121194⟩, True.intro⟩, step121195⟩, True.intro⟩, True.intro⟩, step121196⟩, step121197⟩, step121198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31168 : Forces 13 101 9 [1,8,0,6,0,7,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66034
  decide +kernel

theorem step66035 : Forces 13 101 10 [1,0,8,6,0,7,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step66036 : Forces 13 101 10 [1,9,8,6,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step66037 : Forces 13 101 10 [1,0,8,6,9,7,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step121199 : Forces 13 101 11 [1,0,8,6,0,7,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121200 : Forces 13 101 11 [1,10,8,6,0,7,4,9,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step121201 : Forces 13 101 11 [1,0,8,6,10,7,4,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121202 : Forces 13 101 11 [1,0,8,6,0,7,4,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121203 : Forces 13 101 11 [1,0,8,6,0,7,4,9,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e252622394818a3122082),(1,p 0x14a50a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step66038 : Forces 13 101 10 [1,0,8,6,0,7,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step121199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121200⟩, True.intro⟩, True.intro⟩, step121201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121202⟩, step121203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66039 : Forces 13 101 10 [1,0,8,6,0,7,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step66040 : Forces 13 101 10 [1,0,8,6,0,7,4,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31169 : Forces 13 101 9 [1,0,8,6,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step66035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66036⟩, True.intro⟩, True.intro⟩, step66037⟩, True.intro⟩, True.intro⟩, step66038⟩, step66039⟩, step66040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31170 : Forces 13 101 9 [1,0,0,6,8,7,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step66041 : Forces 13 101 10 [1,0,0,6,0,7,4,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step364682 : Forces 13 101 14 [1,9,0,6,0,7,4,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step364683 : Forces 13 101 14 [1,9,13,6,0,7,4,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step364684 : Forces 13 101 14 [1,9,0,6,13,7,4,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step411958 : Forces 13 101 15 [1,9,0,6,0,7,4,8,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step435742 : Forces 13 101 16 [1,9,14,6,0,7,4,8,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435743 : Forces 13 101 16 [1,9,14,6,15,7,4,8,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step435744 : Forces 13 101 16 [1,9,14,6,0,7,4,8,13,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step411959 : Forces 13 101 15 [1,9,14,6,0,7,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step435742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411960 : Forces 13 101 15 [1,9,0,6,14,7,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step411961 : Forces 13 101 15 [1,9,0,6,0,7,4,8,13,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step364685 : Forces 13 101 14 [1,9,0,6,0,7,4,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step411958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411959⟩, True.intro⟩, step411960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411962 : Forces 13 101 15 [1,9,0,6,0,7,4,8,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step445724 : Forces 13 101 17 [1,9,14,6,0,7,4,8,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step445725 : Forces 13 101 17 [1,9,14,6,16,7,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 4 6 23 ?_
  decide +kernel

theorem step445726 : Forces 13 101 17 [1,9,14,6,0,7,4,8,16,13,2,3] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step435745 : Forces 13 101 16 [1,9,14,6,0,7,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step445724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411963 : Forces 13 101 15 [1,9,14,6,0,7,4,8,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435745
  decide +kernel

theorem step445727 : Forces 13 101 17 [1,9,0,6,14,7,4,8,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445728 : Forces 13 101 17 [1,9,16,6,14,7,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 4 7 25 ?_
  decide +kernel

theorem step445729 : Forces 13 101 17 [1,9,0,6,14,7,4,8,16,13,2,3] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step435746 : Forces 13 101 16 [1,9,0,6,14,7,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step445727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411964 : Forces 13 101 15 [1,9,0,6,14,7,4,8,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435746
  decide +kernel

theorem step411965 : Forces 13 101 15 [1,9,0,6,0,7,4,8,14,13,2,3] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step364686 : Forces 13 101 14 [1,9,0,6,0,7,4,8,0,13,2,3] [] Required := by
  refine splitGap ?_ step411962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411963⟩, True.intro⟩, step411964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281624 : Forces 13 101 13 [1,9,0,6,0,7,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step364682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364683⟩, True.intro⟩, step364684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364685⟩, step364686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193223 : Forces 13 101 12 [1,9,0,6,0,7,4,8,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step281624
  decide +kernel

theorem step121204 : Forces 13 101 11 [1,9,0,6,0,7,4,8,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step193223
  decide +kernel

theorem step66042 : Forces 13 101 10 [1,9,0,6,0,7,4,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121204
  decide +kernel

theorem step121205 : Forces 13 101 11 [1,0,9,6,0,7,4,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121206 : Forces 13 101 11 [1,10,9,6,0,7,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step121207 : Forces 13 101 11 [1,0,9,6,10,7,4,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121208 : Forces 13 101 11 [1,0,9,6,0,7,4,8,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step121209 : Forces 13 101 11 [1,0,9,6,0,7,4,8,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66043 : Forces 13 101 10 [1,0,9,6,0,7,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step121205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121206⟩, True.intro⟩, True.intro⟩, step121207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121208⟩, step121209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66044 : Forces 13 101 10 [1,0,0,6,9,7,4,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66045 : Forces 13 101 10 [1,0,0,6,0,7,4,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66046 : Forces 13 101 10 [1,0,0,6,0,7,4,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31171 : Forces 13 101 9 [1,0,0,6,0,7,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step66041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66042⟩, step66043⟩, True.intro⟩, step66044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66045⟩, step66046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31172 : Forces 13 101 9 [1,0,0,6,0,7,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31173 : Forces 13 101 9 [1,0,0,6,0,7,4,0,0,8,2,3] [] Required := by
  refine priced 8 [(1,p 0x1954941c420c3c72905922082),(1,p 0x26890838529438a1082)] ?_
  decide +kernel

theorem step14173 : Forces 13 101 8 [1,0,0,6,0,7,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step31167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31168⟩, step31169⟩, True.intro⟩, step31170⟩, True.intro⟩, True.intro⟩, step31171⟩, step31172⟩, step31173⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
