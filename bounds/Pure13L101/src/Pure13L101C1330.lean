import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38581 : Forces 13 101 9 [1,0,7,5,0,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step38582 : Forces 13 101 9 [1,8,7,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step38583 : Forces 13 101 9 [1,0,7,5,8,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step80855 : Forces 13 101 10 [1,0,7,5,0,8,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step80856 : Forces 13 101 10 [1,9,7,5,0,8,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step80857 : Forces 13 101 10 [1,0,7,5,9,8,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80858 : Forces 13 101 10 [1,0,7,5,0,8,3,9,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step80859 : Forces 13 101 10 [1,0,7,5,0,8,3,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80860 : Forces 13 101 10 [1,0,7,5,0,8,3,0,0,9,4,2] [] Required := by
  refine priced 10001 [(326,p 0xcb2620e25062241481ca3162882),(870,p 0xca64a0e21061e314814a3122082),(543,p 0x9a2420e14a50e1882)] ?_
  decide +kernel

theorem step38584 : Forces 13 101 9 [1,0,7,5,0,8,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80856⟩, True.intro⟩, True.intro⟩, step80857⟩, True.intro⟩, True.intro⟩, step80858⟩, step80859⟩, step80860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80861 : Forces 13 101 10 [1,0,7,5,0,0,3,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step80862 : Forces 13 101 10 [1,9,7,5,0,0,3,8,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c8962948),(3334,p 0x294a)] ?_
  decide +kernel

theorem step80863 : Forces 13 101 10 [1,0,7,5,9,0,3,8,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step80864 : Forces 13 101 10 [1,0,7,5,0,9,3,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step80865 : Forces 13 101 10 [1,0,7,5,0,0,3,8,9,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x19314918a40c51c9a641481ca3162882),(278,p 0x19314918a40c51c9a239481ca3162882),(555,p 0x64b52489a294814a3122082),(556,p 0x14a50f14a50e1882)] ?_
  decide +kernel

theorem step80866 : Forces 13 101 10 [1,0,7,5,0,0,3,8,0,9,4,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c9a241481ca3162882),(476,p 0xb92940949c896294814a3122082),(397,p 0x4a523cb14a40e1882),(555,p 0xf14a50a1082)] ?_
  decide +kernel

theorem step38585 : Forces 13 101 9 [1,0,7,5,0,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step80861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80862⟩, True.intro⟩, True.intro⟩, step80863⟩, step80864⟩, True.intro⟩, True.intro⟩, step80865⟩, step80866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80867 : Forces 13 101 10 [1,0,7,5,0,0,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step80868 : Forces 13 101 10 [1,9,7,5,0,0,3,0,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step80869 : Forces 13 101 10 [1,0,7,5,9,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80870 : Forces 13 101 10 [1,0,7,5,0,9,3,0,8,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step80871 : Forces 13 101 10 [1,0,7,5,0,0,3,9,8,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step80872 : Forces 13 101 10 [1,0,7,5,0,0,3,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e294814a3122082),(1,p 0x4c941c89e294814a30e1882)] ?_
  decide +kernel

theorem step38586 : Forces 13 101 9 [1,0,7,5,0,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80868⟩, True.intro⟩, True.intro⟩, step80869⟩, step80870⟩, True.intro⟩, step80871⟩, True.intro⟩, step80872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38587 : Forces 13 101 9 [1,0,7,5,0,0,3,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step17356 : Forces 13 101 8 [1,0,7,5,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38582⟩, True.intro⟩, True.intro⟩, step38583⟩, step38584⟩, True.intro⟩, step38585⟩, step38586⟩, step38587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38588 : Forces 13 101 9 [1,0,0,5,7,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step141471 : Forces 13 101 11 [1,8,0,5,7,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step141472 : Forces 13 101 11 [1,8,10,5,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step141473 : Forces 13 101 11 [1,8,0,5,7,10,3,0,0,0,4,2] [] Required := by
  refine priced 10004 [(118,p 0x1965931071483094144a083c718838c2),(1176,p 0xcb29928388418420a2c418820c2),(471,p 0x329a2420e)] ?_
  decide +kernel

theorem step219148 : Forces 13 101 12 [1,8,0,5,7,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219149 : Forces 13 101 12 [1,8,11,5,7,0,3,10,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step219150 : Forces 13 101 12 [1,8,0,5,7,11,3,10,0,0,4,2] [] Required := by
  refine priced 10005 [(435,p 0xcb2625031271693094944a4844718838c2),(435,p 0x196494a04a4e2c418820c2),(1304,p 0x5294)] ?_
  decide +kernel

theorem step421635 : Forces 13 101 15 [1,8,0,5,7,0,3,10,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step440013 : Forces 13 101 16 [1,8,14,5,7,0,3,10,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step440014 : Forces 13 101 16 [1,8,14,5,7,15,3,10,11,0,4,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step440015 : Forces 13 101 16 [1,8,14,5,7,0,3,10,11,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step421636 : Forces 13 101 15 [1,8,14,5,7,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step440013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421637 : Forces 13 101 15 [1,8,0,5,7,14,3,10,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step421638 : Forces 13 101 15 [1,8,0,5,7,0,3,10,11,14,4,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step383185 : Forces 13 101 14 [1,8,0,5,7,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step421635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421636⟩, True.intro⟩, True.intro⟩, step421637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312160 : Forces 13 101 13 [1,8,0,5,7,0,3,10,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step383185
  decide +kernel

theorem step219151 : Forces 13 101 12 [1,8,0,5,7,0,3,10,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step312160
  decide +kernel

theorem step421639 : Forces 13 101 15 [1,8,0,5,7,0,3,10,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447533 : Forces 13 101 17 [1,8,14,5,7,0,3,10,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447534 : Forces 13 101 17 [1,8,14,5,7,16,3,10,0,11,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step447535 : Forces 13 101 17 [1,8,14,5,7,0,3,10,16,11,4,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step440016 : Forces 13 101 16 [1,8,14,5,7,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step447533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447534⟩, True.intro⟩, True.intro⟩, step447535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421640 : Forces 13 101 15 [1,8,14,5,7,0,3,10,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440016
  decide +kernel

theorem step421641 : Forces 13 101 15 [1,8,0,5,7,14,3,10,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421642 : Forces 13 101 15 [1,8,0,5,7,0,3,10,14,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step383186 : Forces 13 101 14 [1,8,0,5,7,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step421639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421640⟩, True.intro⟩, True.intro⟩, step421641⟩, True.intro⟩, True.intro⟩, step421642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312161 : Forces 13 101 13 [1,8,0,5,7,0,3,10,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step383186
  decide +kernel

theorem step219152 : Forces 13 101 12 [1,8,0,5,7,0,3,10,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312161
  decide +kernel

theorem step141474 : Forces 13 101 11 [1,8,0,5,7,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219149⟩, True.intro⟩, True.intro⟩, step219150⟩, True.intro⟩, True.intro⟩, step219151⟩, step219152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219153 : Forces 13 101 12 [1,8,0,5,7,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219154 : Forces 13 101 12 [1,8,11,5,7,0,3,0,10,0,4,2] [] Required := by
  refine priced 10004 [(313,p 0x32629264c41c99262883103986),(312,p 0x1931492a520e4473143988),(625,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step383187 : Forces 13 101 14 [1,8,0,5,7,11,3,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383188 : Forces 13 101 14 [1,8,13,5,7,11,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step383189 : Forces 13 101 14 [1,8,0,5,7,11,3,13,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step383190 : Forces 13 101 14 [1,8,0,5,7,11,3,0,10,13,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step312162 : Forces 13 101 13 [1,8,0,5,7,11,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step383187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383189⟩, True.intro⟩, step383190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219155 : Forces 13 101 12 [1,8,0,5,7,11,3,0,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step312162
  decide +kernel

theorem step383191 : Forces 13 101 14 [1,8,0,5,7,0,3,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383192 : Forces 13 101 14 [1,8,13,5,7,0,3,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step383193 : Forces 13 101 14 [1,8,0,5,7,13,3,11,10,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step383194 : Forces 13 101 14 [1,8,0,5,7,0,3,11,10,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312163 : Forces 13 101 13 [1,8,0,5,7,0,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step383191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383192⟩, True.intro⟩, True.intro⟩, step383193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219156 : Forces 13 101 12 [1,8,0,5,7,0,3,11,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step312163
  decide +kernel

theorem step383195 : Forces 13 101 14 [1,8,0,5,7,0,3,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383196 : Forces 13 101 14 [1,8,13,5,7,0,3,0,10,11,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step383197 : Forces 13 101 14 [1,8,0,5,7,13,3,0,10,11,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step383198 : Forces 13 101 14 [1,8,0,5,7,0,3,13,10,11,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312164 : Forces 13 101 13 [1,8,0,5,7,0,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step383195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383196⟩, True.intro⟩, True.intro⟩, step383197⟩, True.intro⟩, step383198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219157 : Forces 13 101 12 [1,8,0,5,7,0,3,0,10,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312164
  decide +kernel

theorem step141475 : Forces 13 101 11 [1,8,0,5,7,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219154⟩, True.intro⟩, True.intro⟩, step219155⟩, True.intro⟩, step219156⟩, True.intro⟩, step219157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219158 : Forces 13 101 12 [1,8,0,5,7,0,3,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219159 : Forces 13 101 12 [1,8,11,5,7,0,3,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step219160 : Forces 13 101 12 [1,8,0,5,7,11,3,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219161 : Forces 13 101 12 [1,8,0,5,7,0,3,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step383199 : Forces 13 101 14 [1,8,0,5,7,0,3,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383200 : Forces 13 101 14 [1,8,13,5,7,0,3,0,11,10,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step383201 : Forces 13 101 14 [1,8,0,5,7,13,3,0,11,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383202 : Forces 13 101 14 [1,8,0,5,7,0,3,13,11,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step312165 : Forces 13 101 13 [1,8,0,5,7,0,3,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step383199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383200⟩, True.intro⟩, True.intro⟩, step383201⟩, True.intro⟩, step383202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219162 : Forces 13 101 12 [1,8,0,5,7,0,3,0,11,10,4,2] [] Required := by
  refine advance 3 5 ?_ step312165
  decide +kernel

theorem step141476 : Forces 13 101 11 [1,8,0,5,7,0,3,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step219158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219159⟩, True.intro⟩, True.intro⟩, step219160⟩, True.intro⟩, step219161⟩, step219162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80873 : Forces 13 101 10 [1,8,0,5,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141472⟩, True.intro⟩, True.intro⟩, step141473⟩, True.intro⟩, step141474⟩, step141475⟩, step141476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38589 : Forces 13 101 9 [1,8,0,5,7,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80873
  decide +kernel

theorem step38590 : Forces 13 101 9 [1,0,8,5,7,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step38591 : Forces 13 101 9 [1,0,0,5,7,8,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e290612828841089e3882),(882,p 0xcb299283884184922082),(295,p 0x194d121070a1082)] ?_
  decide +kernel

theorem step38592 : Forces 13 101 9 [1,0,0,5,7,0,3,8,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step80874 : Forces 13 101 10 [1,0,0,5,7,0,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219163 : Forces 13 101 12 [1,9,0,5,7,0,3,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219164 : Forces 13 101 12 [1,9,11,5,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 10004 [(313,p 0x32629264c41c99262883103986),(312,p 0x1931492a520e4473143988),(625,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step219165 : Forces 13 101 12 [1,9,0,5,7,11,3,0,8,0,4,2] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c518828c2),(973,p 0x3262924c941c420c2c418820c2),(108,p 0x64c524992838841820c6)] ?_
  decide +kernel

theorem step219166 : Forces 13 101 12 [1,9,0,5,7,0,3,11,8,0,4,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931449883c518828c2),(416,p 0xc98a48c520628e4c8314398834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step383203 : Forces 13 101 14 [1,9,0,5,7,0,3,0,8,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383204 : Forces 13 101 14 [1,9,13,5,7,0,3,0,8,11,4,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step383205 : Forces 13 101 14 [1,9,0,5,7,13,3,0,8,11,4,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step383206 : Forces 13 101 14 [1,9,0,5,7,0,3,13,8,11,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312166 : Forces 13 101 13 [1,9,0,5,7,0,3,0,8,11,4,2] [] Required := by
  refine splitGap ?_ step383203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383204⟩, True.intro⟩, True.intro⟩, step383205⟩, True.intro⟩, step383206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219167 : Forces 13 101 12 [1,9,0,5,7,0,3,0,8,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312166
  decide +kernel

theorem step141477 : Forces 13 101 11 [1,9,0,5,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step219163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219164⟩, True.intro⟩, True.intro⟩, step219165⟩, True.intro⟩, step219166⟩, True.intro⟩, step219167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80875 : Forces 13 101 10 [1,9,0,5,7,0,3,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141477
  decide +kernel

theorem step80876 : Forces 13 101 10 [1,0,9,5,7,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80877 : Forces 13 101 10 [1,0,0,5,7,9,3,0,8,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step80878 : Forces 13 101 10 [1,0,0,5,7,0,3,9,8,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step80879 : Forces 13 101 10 [1,0,0,5,7,0,3,0,8,9,4,2] [] Required := by
  refine priced 10001 [(323,p 0x64c41c99062873106962882),(967,p 0x54941c88e62873105922082)] ?_
  decide +kernel

theorem step38593 : Forces 13 101 9 [1,0,0,5,7,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80875⟩, step80876⟩, True.intro⟩, True.intro⟩, step80877⟩, True.intro⟩, step80878⟩, True.intro⟩, step80879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38594 : Forces 13 101 9 [1,0,0,5,7,0,3,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step17357 : Forces 13 101 8 [1,0,0,5,7,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38589⟩, step38590⟩, True.intro⟩, True.intro⟩, step38591⟩, True.intro⟩, step38592⟩, step38593⟩, step38594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38595 : Forces 13 101 9 [1,0,0,5,0,7,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step219168 : Forces 13 101 12 [1,8,0,5,0,7,3,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step312167 : Forces 13 101 13 [1,8,11,5,0,7,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step312168 : Forces 13 101 13 [1,8,11,5,12,7,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step383207 : Forces 13 101 14 [1,8,11,5,0,7,3,12,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step383208 : Forces 13 101 14 [1,8,11,5,13,7,3,12,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step383209 : Forces 13 101 14 [1,8,11,5,0,7,3,12,13,0,4,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step383210 : Forces 13 101 14 [1,8,11,5,0,7,3,12,0,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step312169 : Forces 13 101 13 [1,8,11,5,0,7,3,12,0,0,4,2] [] Required := by
  refine splitGap ?_ step383207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383209⟩, step383210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383211 : Forces 13 101 14 [1,8,11,5,0,7,3,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383212 : Forces 13 101 14 [1,8,11,5,13,7,3,0,12,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step383213 : Forces 13 101 14 [1,8,11,5,0,7,3,13,12,0,4,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step383214 : Forces 13 101 14 [1,8,11,5,0,7,3,0,12,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step312170 : Forces 13 101 13 [1,8,11,5,0,7,3,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step383211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383212⟩, True.intro⟩, True.intro⟩, step383213⟩, True.intro⟩, step383214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312171 : Forces 13 101 13 [1,8,11,5,0,7,3,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219169 : Forces 13 101 12 [1,8,11,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312168⟩, True.intro⟩, True.intro⟩, step312169⟩, step312170⟩, step312171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312172 : Forces 13 101 13 [1,8,0,5,11,7,3,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step312173 : Forces 13 101 13 [1,8,12,5,11,7,3,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step312174 : Forces 13 101 13 [1,8,0,5,11,7,3,12,0,0,4,2] [] Required := by
  refine priced 9997 [(333,p 0xcb2625031271893094944a4844718838c2),(667,p 0x196494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step312175 : Forces 13 101 13 [1,8,0,5,11,7,3,0,12,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step312176 : Forces 13 101 13 [1,8,0,5,11,7,3,0,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step219170 : Forces 13 101 12 [1,8,0,5,11,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step312172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312174⟩, step312175⟩, step312176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312177 : Forces 13 101 13 [1,8,0,5,0,7,3,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312178 : Forces 13 101 13 [1,8,12,5,0,7,3,11,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step383215 : Forces 13 101 14 [1,8,0,5,12,7,3,11,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383216 : Forces 13 101 14 [1,8,13,5,12,7,3,11,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383217 : Forces 13 101 14 [1,8,0,5,12,7,3,11,13,0,4,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step383218 : Forces 13 101 14 [1,8,0,5,12,7,3,11,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312179 : Forces 13 101 13 [1,8,0,5,12,7,3,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step383215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383217⟩, step383218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383219 : Forces 13 101 14 [1,8,0,5,0,7,3,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383220 : Forces 13 101 14 [1,8,13,5,0,7,3,11,12,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step383221 : Forces 13 101 14 [1,8,0,5,13,7,3,11,12,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step440017 : Forces 13 101 16 [1,8,0,5,0,7,3,11,12,13,4,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step440018 : Forces 13 101 16 [1,8,15,5,0,7,3,11,12,13,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step440019 : Forces 13 101 16 [1,8,0,5,15,7,3,11,12,13,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step421643 : Forces 13 101 15 [1,8,0,5,0,7,3,11,12,13,4,2] [] Required := by
  refine splitGap ?_ step440017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440018⟩, True.intro⟩, step440019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383222 : Forces 13 101 14 [1,8,0,5,0,7,3,11,12,13,4,2] [] Required := by
  refine advance 6 8 ?_ step421643
  decide +kernel

theorem step312180 : Forces 13 101 13 [1,8,0,5,0,7,3,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step383219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383220⟩, True.intro⟩, step383221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383223 : Forces 13 101 14 [1,8,0,5,0,7,3,11,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383224 : Forces 13 101 14 [1,8,13,5,0,7,3,11,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step383225 : Forces 13 101 14 [1,8,0,5,13,7,3,11,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step440020 : Forces 13 101 16 [1,8,0,5,0,7,3,11,13,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step440021 : Forces 13 101 16 [1,8,15,5,0,7,3,11,13,12,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step440022 : Forces 13 101 16 [1,8,0,5,15,7,3,11,13,12,4,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step421644 : Forces 13 101 15 [1,8,0,5,0,7,3,11,13,12,4,2] [] Required := by
  refine splitGap ?_ step440020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440021⟩, True.intro⟩, step440022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383226 : Forces 13 101 14 [1,8,0,5,0,7,3,11,13,12,4,2] [] Required := by
  refine advance 6 8 ?_ step421644
  decide +kernel

theorem step312181 : Forces 13 101 13 [1,8,0,5,0,7,3,11,0,12,4,2] [] Required := by
  refine splitGap ?_ step383223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383224⟩, True.intro⟩, step383225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219171 : Forces 13 101 12 [1,8,0,5,0,7,3,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step312177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312178⟩, True.intro⟩, step312179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312180⟩, step312181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312182 : Forces 13 101 13 [1,8,0,5,0,7,3,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step383227 : Forces 13 101 14 [1,8,12,5,0,7,3,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383228 : Forces 13 101 14 [1,8,12,5,13,7,3,0,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step421645 : Forces 13 101 15 [1,8,12,5,0,7,3,13,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step421646 : Forces 13 101 15 [1,8,12,5,14,7,3,13,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step421647 : Forces 13 101 15 [1,8,12,5,0,7,3,13,11,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step383229 : Forces 13 101 14 [1,8,12,5,0,7,3,13,11,0,4,2] [] Required := by
  refine splitGap ?_ step421645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383230 : Forces 13 101 14 [1,8,12,5,0,7,3,0,11,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step312183 : Forces 13 101 13 [1,8,12,5,0,7,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step383227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383228⟩, True.intro⟩, True.intro⟩, step383229⟩, True.intro⟩, step383230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312184 : Forces 13 101 13 [1,8,0,5,12,7,3,0,11,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step383231 : Forces 13 101 14 [1,8,0,5,0,7,3,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383232 : Forces 13 101 14 [1,8,13,5,0,7,3,12,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step383233 : Forces 13 101 14 [1,8,0,5,13,7,3,12,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step421648 : Forces 13 101 15 [1,8,0,5,0,7,3,12,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421649 : Forces 13 101 15 [1,8,14,5,0,7,3,12,11,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421650 : Forces 13 101 15 [1,8,0,5,14,7,3,12,11,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step383234 : Forces 13 101 14 [1,8,0,5,0,7,3,12,11,13,4,2] [] Required := by
  refine splitGap ?_ step421648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421649⟩, True.intro⟩, step421650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312185 : Forces 13 101 13 [1,8,0,5,0,7,3,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step383231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383232⟩, True.intro⟩, step383233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383235 : Forces 13 101 14 [1,8,0,5,0,7,3,0,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step383236 : Forces 13 101 14 [1,8,13,5,0,7,3,0,11,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step383237 : Forces 13 101 14 [1,8,0,5,13,7,3,0,11,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step383238 : Forces 13 101 14 [1,8,0,5,0,7,3,13,11,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step312186 : Forces 13 101 13 [1,8,0,5,0,7,3,0,11,12,4,2] [] Required := by
  refine splitGap ?_ step383235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383236⟩, True.intro⟩, step383237⟩, True.intro⟩, True.intro⟩, step383238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219172 : Forces 13 101 12 [1,8,0,5,0,7,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step312182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312183⟩, True.intro⟩, step312184⟩, True.intro⟩, True.intro⟩, step312185⟩, True.intro⟩, step312186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312187 : Forces 13 101 13 [1,8,0,5,0,7,3,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step312188 : Forces 13 101 13 [1,8,12,5,0,7,3,0,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312189 : Forces 13 101 13 [1,8,0,5,12,7,3,0,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312190 : Forces 13 101 13 [1,8,0,5,0,7,3,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step383239 : Forces 13 101 14 [1,8,0,5,0,7,3,0,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step383240 : Forces 13 101 14 [1,8,13,5,0,7,3,0,12,11,4,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step383241 : Forces 13 101 14 [1,8,0,5,13,7,3,0,12,11,4,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step383242 : Forces 13 101 14 [1,8,0,5,0,7,3,13,12,11,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step312191 : Forces 13 101 13 [1,8,0,5,0,7,3,0,12,11,4,2] [] Required := by
  refine splitGap ?_ step383239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383240⟩, True.intro⟩, step383241⟩, True.intro⟩, True.intro⟩, step383242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219173 : Forces 13 101 12 [1,8,0,5,0,7,3,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step312187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312188⟩, True.intro⟩, step312189⟩, True.intro⟩, True.intro⟩, step312190⟩, step312191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141478 : Forces 13 101 11 [1,8,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step219168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219169⟩, True.intro⟩, step219170⟩, True.intro⟩, True.intro⟩, step219171⟩, step219172⟩, step219173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80880 : Forces 13 101 10 [1,8,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141478
  decide +kernel

theorem step38596 : Forces 13 101 9 [1,8,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80880
  decide +kernel

theorem step80881 : Forces 13 101 10 [1,0,8,5,0,7,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step80882 : Forces 13 101 10 [1,9,8,5,0,7,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80883 : Forces 13 101 10 [1,0,8,5,9,7,3,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step80884 : Forces 13 101 10 [1,0,8,5,0,7,3,9,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0624e312626414820a31e3882),(1,p 0x324a5214a50e1882),(2,p 0x1525290a1082)] ?_
  decide +kernel

theorem step80885 : Forces 13 101 10 [1,0,8,5,0,7,3,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step80886 : Forces 13 101 10 [1,0,8,5,0,7,3,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step38597 : Forces 13 101 9 [1,0,8,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80882⟩, True.intro⟩, True.intro⟩, step80883⟩, True.intro⟩, True.intro⟩, step80884⟩, step80885⟩, step80886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38598 : Forces 13 101 9 [1,0,0,5,8,7,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e290612828841089e3882),(882,p 0xcb299283884184922082),(295,p 0x194d121070a1082)] ?_
  decide +kernel

theorem step80887 : Forces 13 101 10 [1,0,0,5,0,7,3,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step80888 : Forces 13 101 10 [1,9,0,5,0,7,3,8,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80889 : Forces 13 101 10 [1,0,9,5,0,7,3,8,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0624e312626414820a31e3882),(1,p 0x324a5214a50e1882),(2,p 0x1525290a1082)] ?_
  decide +kernel

theorem step80890 : Forces 13 101 10 [1,0,0,5,9,7,3,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step80891 : Forces 13 101 10 [1,0,0,5,0,7,3,8,9,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x64c52452904472906922082),(384,p 0x64c52452903c72904922082),(385,p 0x3262923c72904922082),(384,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step80892 : Forces 13 101 10 [1,0,0,5,0,7,3,8,0,9,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c524c4482906922082),(3,p 0x12948629448a1082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step38599 : Forces 13 101 9 [1,0,0,5,0,7,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step80887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80888⟩, step80889⟩, True.intro⟩, step80890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80891⟩, step80892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38600 : Forces 13 101 9 [1,0,0,5,0,7,3,0,8,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step80893 : Forces 13 101 10 [1,0,0,5,0,7,3,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step80894 : Forces 13 101 10 [1,9,0,5,0,7,3,0,0,8,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step80895 : Forces 13 101 10 [1,0,9,5,0,7,3,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step80896 : Forces 13 101 10 [1,0,0,5,9,7,3,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step80897 : Forces 13 101 10 [1,0,0,5,0,7,3,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80898 : Forces 13 101 10 [1,0,0,5,0,7,3,0,9,8,4,2] [] Required := by
  refine priced 10001 [(385,p 0x5c941c4a0c3c72904922082),(769,p 0x4c941c420c3c62904922082),(769,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step38601 : Forces 13 101 9 [1,0,0,5,0,7,3,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step80893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80894⟩, step80895⟩, True.intro⟩, step80896⟩, True.intro⟩, True.intro⟩, step80897⟩, step80898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17358 : Forces 13 101 8 [1,0,0,5,0,7,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38596⟩, step38597⟩, True.intro⟩, step38598⟩, True.intro⟩, True.intro⟩, step38599⟩, step38600⟩, step38601⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
