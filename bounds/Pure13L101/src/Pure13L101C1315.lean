import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7966 : Forces 13 101 7 [1,0,5,0,0,0,3,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step7967 : Forces 13 101 7 [1,6,5,0,0,0,3,4,0,0,0,2] [] Required := by
  refine collision 0 2 6 8 7 ?_
  decide +kernel

theorem step7968 : Forces 13 101 7 [1,0,5,6,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step7969 : Forces 13 101 7 [1,0,5,0,6,0,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0xcb2c98940c49c99262911c83162882),(313,p 0xcb2a92940949c890628b1483122082),(1250,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7970 : Forces 13 101 7 [1,0,5,0,0,6,3,4,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7971 : Forces 13 101 7 [1,0,5,0,0,0,3,4,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step7972 : Forces 13 101 7 [1,0,5,0,0,0,3,4,0,6,0,2] [] Required := by
  refine priced 10001 [(244,p 0xc98b51931281893934511c83162882),(691,p 0xc98b517292814939144b1483122082),(81,p 0xc98b515292812939144b1483122082),(244,p 0xc98b51525281293913cb14830e1882),(610,p 0x19316a12948f2c910830e1882),(366,p 0xb5ac294a)] ?_
  decide +kernel

theorem step80339 : Forces 13 101 10 [1,0,5,0,0,0,3,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step80340 : Forces 13 101 10 [1,9,5,0,0,0,3,4,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a502527225962106),(3334,p 0x294a)] ?_
  decide +kernel

theorem step80341 : Forces 13 101 10 [1,0,5,9,0,0,3,4,0,0,6,2] [] Required := by
  refine priced 10003 [(380,p 0x32c98940c49c9a2414820a3162882),(55,p 0x32c98940c49c9a2394814a3162882),(652,p 0x32a92940949c89e294814a3122082),(435,p 0x195494a04a4e44b14a4122082)] ?_
  decide +kernel

theorem step141028 : Forces 13 101 11 [1,0,5,0,9,0,3,4,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311831 : Forces 13 101 13 [1,10,5,0,9,0,3,4,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311832 : Forces 13 101 13 [1,10,5,12,9,0,3,4,0,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x32c98940c49c99062883103986),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step311833 : Forces 13 101 13 [1,10,5,0,9,12,3,4,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step311834 : Forces 13 101 13 [1,10,5,0,9,0,3,4,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step383006 : Forces 13 101 14 [1,10,5,0,9,0,3,4,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383007 : Forces 13 101 14 [1,10,5,13,9,0,3,4,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step383008 : Forces 13 101 14 [1,10,5,0,9,13,3,4,0,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step383009 : Forces 13 101 14 [1,10,5,0,9,0,3,4,13,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step311835 : Forces 13 101 13 [1,10,5,0,9,0,3,4,0,12,6,2] [] Required := by
  refine splitGap ?_ step383006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383007⟩, True.intro⟩, step383008⟩, True.intro⟩, True.intro⟩, step383009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218682 : Forces 13 101 12 [1,10,5,0,9,0,3,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step311831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311832⟩, True.intro⟩, step311833⟩, True.intro⟩, True.intro⟩, step311834⟩, step311835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141029 : Forces 13 101 11 [1,10,5,0,9,0,3,4,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step218682
  decide +kernel

theorem step141030 : Forces 13 101 11 [1,0,5,10,9,0,3,4,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step141031 : Forces 13 101 11 [1,0,5,0,9,10,3,4,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step141032 : Forces 13 101 11 [1,0,5,0,9,0,3,4,10,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step218683 : Forces 13 101 12 [1,0,5,0,9,0,3,4,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218684 : Forces 13 101 12 [1,11,5,0,9,0,3,4,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step218685 : Forces 13 101 12 [1,0,5,11,9,0,3,4,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step218686 : Forces 13 101 12 [1,0,5,0,9,11,3,4,0,10,6,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step218687 : Forces 13 101 12 [1,0,5,0,9,0,3,4,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step141033 : Forces 13 101 11 [1,0,5,0,9,0,3,4,0,10,6,2] [] Required := by
  refine splitGap ?_ step218683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218684⟩, True.intro⟩, step218685⟩, True.intro⟩, step218686⟩, True.intro⟩, True.intro⟩, step218687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80342 : Forces 13 101 10 [1,0,5,0,9,0,3,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step141028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141029⟩, True.intro⟩, step141030⟩, True.intro⟩, step141031⟩, True.intro⟩, True.intro⟩, step141032⟩, step141033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80343 : Forces 13 101 10 [1,0,5,0,0,9,3,4,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x32c98940c49c624c55320831e3882),(252,p 0x32c98940c49c624c4d120831a3082),(1263,p 0xca64a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80344 : Forces 13 101 10 [1,0,5,0,0,0,3,4,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf1883162882),(513,p 0x14a5112c910830e1882),(256,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step141034 : Forces 13 101 11 [1,0,5,0,0,0,3,4,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step141035 : Forces 13 101 11 [1,10,5,0,0,0,3,4,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141036 : Forces 13 101 11 [1,0,5,10,0,0,3,4,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218688 : Forces 13 101 12 [1,0,5,0,10,0,3,4,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step218689 : Forces 13 101 12 [1,11,5,0,10,0,3,4,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step218690 : Forces 13 101 12 [1,0,5,11,10,0,3,4,0,9,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step218691 : Forces 13 101 12 [1,0,5,0,10,11,3,4,0,9,6,2] [] Required := by
  refine priced 10004 [(395,p 0x64c4a0624e31261492912083162882),(526,p 0x992940b14830e1882),(658,p 0x264a5014840e1882),(526,p 0x4a5214840e1882)] ?_
  decide +kernel

theorem step218692 : Forces 13 101 12 [1,0,5,0,10,0,3,4,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step141037 : Forces 13 101 11 [1,0,5,0,10,0,3,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step218688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218689⟩, True.intro⟩, step218690⟩, True.intro⟩, step218691⟩, True.intro⟩, True.intro⟩, step218692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141038 : Forces 13 101 11 [1,0,5,0,0,10,3,4,0,9,6,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step141039 : Forces 13 101 11 [1,0,5,0,0,0,3,4,10,9,6,2] [] Required := by
  refine collision 6 9 9 12 17 ?_
  decide +kernel

theorem step80345 : Forces 13 101 10 [1,0,5,0,0,0,3,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step141034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141035⟩, True.intro⟩, step141036⟩, step141037⟩, step141038⟩, True.intro⟩, True.intro⟩, step141039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38319 : Forces 13 101 9 [1,0,5,0,0,0,3,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step80339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80340⟩, True.intro⟩, step80341⟩, step80342⟩, step80343⟩, True.intro⟩, True.intro⟩, step80344⟩, step80345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17196 : Forces 13 101 8 [1,0,5,0,0,0,3,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38319
  decide +kernel

theorem step7973 : Forces 13 101 7 [1,0,5,0,0,0,3,4,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step17196
  decide +kernel

theorem step3091 : Forces 13 101 6 [1,0,5,0,0,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7967⟩, True.intro⟩, step7968⟩, step7969⟩, step7970⟩, True.intro⟩, True.intro⟩, step7971⟩, step7972⟩, step7973⟩, True.intro⟩
  decide +kernel

theorem step7974 : Forces 13 101 7 [1,0,0,5,0,0,3,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931281293934472905962882),(1,p 0x1965925281293913c62904922082),(1,p 0xcb2992940f34529038e1882)] ?_
  decide +kernel

theorem step7975 : Forces 13 101 7 [1,6,0,5,0,0,3,4,0,0,0,2] [] Required := by
  refine collision 0 2 6 8 7 ?_
  decide +kernel

theorem step7976 : Forces 13 101 7 [1,0,6,5,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step7977 : Forces 13 101 7 [1,0,0,5,6,0,3,4,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2c96940a49c89062883105962882)] ?_
  decide +kernel

theorem step7978 : Forces 13 101 7 [1,0,0,5,0,6,3,4,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7979 : Forces 13 101 7 [1,0,0,5,0,0,3,4,6,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7980 : Forces 13 101 7 [1,0,0,5,0,0,3,4,0,6,0,2] [] Required := by
  refine priced 9998 [(222,p 0xc98b51931281893954482907962882),(111,p 0xc98b51931281893934482907962882),(278,p 0xc98b51931281893934482906962882),(111,p 0xc98b51931281693934482906962882),(222,p 0x19316a1294912c52904922082),(278,p 0x19316a1294912c529048e1882),(889,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step7981 : Forces 13 101 7 [1,0,0,5,0,0,3,4,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x65931281893934482907962882),(666,p 0x3299294112c529048e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step3092 : Forces 13 101 6 [1,0,0,5,0,0,3,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7975⟩, step7976⟩, True.intro⟩, step7977⟩, step7978⟩, True.intro⟩, True.intro⟩, step7979⟩, step7980⟩, step7981⟩, True.intro⟩
  decide +kernel

theorem step3093 : Forces 13 101 6 [1,0,0,0,5,0,3,4,0,0,0,2] [] Required := by
  refine priced 9999 [(96,p 0x19659312818939524c52289e3882),(577,p 0x19659312818939324c5227962882),(48,p 0x19655292814939120c51e5962882),(48,p 0x19655252812939120c5165922082),(1106,p 0x64a52838a1082),(240,p 0x5ca52838a1082),(433,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3094 : Forces 13 101 6 [1,0,0,0,0,5,3,4,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3095 : Forces 13 101 6 [1,0,0,0,0,0,3,4,5,0,0,2] [] Required := by
  refine priced 10002 [(364,p 0x1964c52462903147329a27962882),(181,p 0x1964c524629031472a99e5962882),(61,p 0xcb2629231482689e5962882),(182,p 0xcb2629231482689e5922082),(848,p 0xc5ac59238e1882)] ?_
  decide +kernel

theorem step7982 : Forces 13 101 7 [1,0,0,0,0,0,3,4,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step7983 : Forces 13 101 7 [1,6,0,0,0,0,3,4,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 7 ?_
  decide +kernel

theorem step7984 : Forces 13 101 7 [1,0,6,0,0,0,3,4,0,5,0,2] [] Required := by
  refine priced 5001 [(213,p 0xc98b51931281893934511883162882),(53,p 0xc98b519312818939144f1483162882),(266,p 0xc98b515292814939144b1483122082),(319,p 0x3262d43cb10840e1882)] ?_
  decide +kernel

theorem step7985 : Forces 13 101 7 [1,0,0,6,0,0,3,4,0,5,0,2] [] Required := by
  refine priced 9998 [(222,p 0xc98b51931281893954482907962882),(111,p 0xc98b51931281893934482907962882),(278,p 0xc98b51931281893934482906962882),(111,p 0xc98b51931281693934482906962882),(222,p 0x19316a1294912c52904922082),(278,p 0x19316a1294912c529048e1882),(889,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step7986 : Forces 13 101 7 [1,0,0,0,6,0,3,4,0,5,0,2] [] Required := by
  refine priced 10001 [(106,p 0xc98b519312818939528c52289e3882),(532,p 0xc98b519312818939324c5227962882),(107,p 0xc98b519292814939120c5225962882),(1489,p 0xc5ac38a1082),(319,p 0xa1082)] ?_
  decide +kernel

theorem step7987 : Forces 13 101 7 [1,0,0,0,0,6,3,4,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7988 : Forces 13 101 7 [1,0,0,0,0,0,3,4,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682689e5962882),(1,p 0x3262d431692279a4922082),(1,p 0x19316a1e69638e1882)] ?_
  decide +kernel

theorem step7989 : Forces 13 101 7 [1,0,0,0,0,0,3,4,0,5,6,2] [] Required := by
  refine priced 9998 [(59,p 0x3262503127328a289a3082),(39,p 0x32625031272e8a27962882),(78,p 0x32625025272289e6962882),(863,p 0x32625025272289a5922082),(1647,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step3096 : Forces 13 101 6 [1,0,0,0,0,0,3,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step7982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7983⟩, step7984⟩, step7985⟩, step7986⟩, step7987⟩, True.intro⟩, True.intro⟩, step7988⟩, True.intro⟩, step7989⟩, True.intro⟩
  decide +kernel

theorem step3097 : Forces 13 101 6 [1,0,0,0,0,0,3,4,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step3098 : Forces 13 101 6 [1,0,0,0,0,0,3,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a49925072689e5962882),(1,p 0x32c98a49325072279a4922082),(1,p 0xc98a51321071e69638e1882)] ?_
  decide +kernel

theorem step17197 : Forces 13 101 8 [1,5,0,0,0,0,3,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step38320 : Forces 13 101 9 [1,5,7,0,0,0,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step38321 : Forces 13 101 9 [1,5,7,8,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step80346 : Forces 13 101 10 [1,5,7,0,8,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80347 : Forces 13 101 10 [1,5,7,9,8,0,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step80348 : Forces 13 101 10 [1,5,7,0,8,9,3,0,4,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80349 : Forces 13 101 10 [1,5,7,0,8,0,3,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step80350 : Forces 13 101 10 [1,5,7,0,8,0,3,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step141040 : Forces 13 101 11 [1,5,7,0,8,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step141041 : Forces 13 101 11 [1,5,7,10,8,0,3,0,4,0,9,2] [] Required := by
  refine priced 10000 [(556,p 0x193149264a0e4473143988),(555,p 0xc94a493250722318a),(1111,p 0xc94a49325071e318a)] ?_
  decide +kernel

theorem step141042 : Forces 13 101 11 [1,5,7,0,8,10,3,0,4,0,9,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step141043 : Forces 13 101 11 [1,5,7,0,8,0,3,10,4,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step141044 : Forces 13 101 11 [1,5,7,0,8,0,3,0,4,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a520e3c731458a41842082102),(1666,p 0x398c)] ?_
  decide +kernel

theorem step80351 : Forces 13 101 10 [1,5,7,0,8,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141041⟩, True.intro⟩, step141042⟩, True.intro⟩, step141043⟩, True.intro⟩, step141044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38322 : Forces 13 101 9 [1,5,7,0,8,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80347⟩, True.intro⟩, step80348⟩, True.intro⟩, step80349⟩, True.intro⟩, step80350⟩, step80351⟩, True.intro⟩
  decide +kernel

theorem step80352 : Forces 13 101 10 [1,5,7,0,0,8,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step80353 : Forces 13 101 10 [1,5,7,9,0,8,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262924c941c420c3c52902946),(1,p 0xcb252924c941c420c3c52902946)] ?_
  decide +kernel

theorem step141045 : Forces 13 101 11 [1,5,7,0,9,8,3,0,4,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step141046 : Forces 13 101 11 [1,5,7,10,9,8,3,0,4,0,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step141047 : Forces 13 101 11 [1,5,7,0,9,8,3,10,4,0,0,2] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step141048 : Forces 13 101 11 [1,5,7,0,9,8,3,0,4,10,0,2] [] Required := by
  refine priced 10001 [(769,p 0x19316a18b495290712830841478a41852082902),(385,p 0xc98b50c5a4a94838941858a41842082102),(3077,p 0x5ad6)] ?_
  decide +kernel

theorem step141049 : Forces 13 101 11 [1,5,7,0,9,8,3,0,4,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step80354 : Forces 13 101 10 [1,5,7,0,9,8,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step141045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141047⟩, True.intro⟩, step141048⟩, step141049⟩, True.intro⟩
  decide +kernel

theorem step80355 : Forces 13 101 10 [1,5,7,0,0,8,3,9,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step80356 : Forces 13 101 10 [1,5,7,0,0,8,3,0,4,9,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step80357 : Forces 13 101 10 [1,5,7,0,0,8,3,0,4,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38323 : Forces 13 101 9 [1,5,7,0,0,8,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80353⟩, step80354⟩, True.intro⟩, True.intro⟩, step80355⟩, True.intro⟩, step80356⟩, step80357⟩, True.intro⟩
  decide +kernel

theorem step38324 : Forces 13 101 9 [1,5,7,0,0,0,3,8,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step38325 : Forces 13 101 9 [1,5,7,0,0,0,3,0,4,8,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step80358 : Forces 13 101 10 [1,5,7,0,0,0,3,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step80359 : Forces 13 101 10 [1,5,7,9,0,0,3,0,4,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step218693 : Forces 13 101 12 [1,5,7,0,9,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218694 : Forces 13 101 12 [1,5,7,11,9,0,3,0,4,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step439932 : Forces 13 101 16 [1,5,7,0,9,11,3,0,4,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447465 : Forces 13 101 17 [1,5,7,15,9,11,3,0,4,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447466 : Forces 13 101 17 [1,5,7,15,9,11,3,16,4,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step447467 : Forces 13 101 17 [1,5,7,15,9,11,3,0,4,16,8,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step439933 : Forces 13 101 16 [1,5,7,15,9,11,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step447465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447466⟩, True.intro⟩, step447467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447468 : Forces 13 101 17 [1,5,7,0,9,11,3,15,4,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447469 : Forces 13 101 17 [1,5,7,16,9,11,3,15,4,0,8,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step447470 : Forces 13 101 17 [1,5,7,0,9,11,3,15,4,16,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step439934 : Forces 13 101 16 [1,5,7,0,9,11,3,15,4,0,8,2] [] Required := by
  refine splitGap ?_ step447468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439935 : Forces 13 101 16 [1,5,7,0,9,11,3,0,4,15,8,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step421526 : Forces 13 101 15 [1,5,7,0,9,11,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step439932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439934⟩, True.intro⟩, step439935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383010 : Forces 13 101 14 [1,5,7,0,9,11,3,0,4,0,8,2] [] Required := by
  refine advance 5 7 ?_ step421526
  decide +kernel

theorem step311836 : Forces 13 101 13 [1,5,7,0,9,11,3,0,4,0,8,2] [] Required := by
  refine advance 0 3 ?_ step383010
  decide +kernel

theorem step218695 : Forces 13 101 12 [1,5,7,0,9,11,3,0,4,0,8,2] [] Required := by
  refine advance 1 3 ?_ step311836
  decide +kernel

theorem step218696 : Forces 13 101 12 [1,5,7,0,9,0,3,11,4,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x14a5073182108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step218697 : Forces 13 101 12 [1,5,7,0,9,0,3,0,4,11,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(1666,p 0x89083873182108)] ?_
  decide +kernel

theorem step141050 : Forces 13 101 11 [1,5,7,0,9,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218694⟩, True.intro⟩, step218695⟩, True.intro⟩, step218696⟩, True.intro⟩, step218697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80360 : Forces 13 101 10 [1,5,7,0,9,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141050
  decide +kernel

theorem step80361 : Forces 13 101 10 [1,5,7,0,0,9,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80362 : Forces 13 101 10 [1,5,7,0,0,0,3,9,4,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step80363 : Forces 13 101 10 [1,5,7,0,0,0,3,0,4,9,8,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step38326 : Forces 13 101 9 [1,5,7,0,0,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step80358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80359⟩, step80360⟩, step80361⟩, True.intro⟩, step80362⟩, True.intro⟩, step80363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17198 : Forces 13 101 8 [1,5,7,0,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38321⟩, step38322⟩, step38323⟩, True.intro⟩, step38324⟩, True.intro⟩, step38325⟩, step38326⟩, True.intro⟩
  decide +kernel

theorem step38327 : Forces 13 101 9 [1,5,0,7,0,0,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38328 : Forces 13 101 9 [1,5,8,7,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step38329 : Forces 13 101 9 [1,5,0,7,8,0,3,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492a520e4c731439882c518828c2),(1,p 0x65931492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step38330 : Forces 13 101 9 [1,5,0,7,0,8,3,0,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step38331 : Forces 13 101 9 [1,5,0,7,0,0,3,8,4,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a40c51caa6414834518828c2),(1,p 0x659314914a40a51c9a239482c518828c2),(1,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step38332 : Forces 13 101 9 [1,5,0,7,0,0,3,0,4,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step80364 : Forces 13 101 10 [1,5,0,7,0,0,3,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step80365 : Forces 13 101 10 [1,5,9,7,0,0,3,0,4,0,8,2] [] Required := by
  refine priced 10000 [(513,p 0x193149264a0e4cf1ca40a51852882942),(769,p 0x64c52499283913c52902946),(769,p 0x2e52924c941c7962948),(513,p 0x318c)] ?_
  decide +kernel

theorem step218698 : Forces 13 101 12 [1,5,0,7,9,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218699 : Forces 13 101 12 [1,5,11,7,9,0,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311837 : Forces 13 101 13 [1,5,0,7,9,11,3,0,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311838 : Forces 13 101 13 [1,5,12,7,9,11,3,0,4,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step311839 : Forces 13 101 13 [1,5,0,7,9,11,3,12,4,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step311840 : Forces 13 101 13 [1,5,0,7,9,11,3,0,4,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step218700 : Forces 13 101 12 [1,5,0,7,9,11,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step311837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311839⟩, True.intro⟩, step311840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218701 : Forces 13 101 12 [1,5,0,7,9,0,3,11,4,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step311841 : Forces 13 101 13 [1,5,0,7,9,0,3,0,4,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311842 : Forces 13 101 13 [1,5,12,7,9,0,3,0,4,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step311843 : Forces 13 101 13 [1,5,0,7,9,12,3,0,4,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step311844 : Forces 13 101 13 [1,5,0,7,9,0,3,12,4,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218702 : Forces 13 101 12 [1,5,0,7,9,0,3,0,4,11,8,2] [] Required := by
  refine splitGap ?_ step311841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311842⟩, True.intro⟩, True.intro⟩, step311843⟩, True.intro⟩, step311844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141051 : Forces 13 101 11 [1,5,0,7,9,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218699⟩, True.intro⟩, True.intro⟩, step218700⟩, True.intro⟩, step218701⟩, True.intro⟩, step218702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80366 : Forces 13 101 10 [1,5,0,7,9,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141051
  decide +kernel

theorem step80367 : Forces 13 101 10 [1,5,0,7,0,9,3,0,4,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step80368 : Forces 13 101 10 [1,5,0,7,0,0,3,9,4,0,8,2] [] Required := by
  refine priced 10001 [(406,p 0x19314918a40c51caa6414834518828c2),(152,p 0x19314918a40c51c9a239482c518828c2),(305,p 0x19314914a40a51c99e39482c518828c2),(457,p 0x294a1e294a24318818c2)] ?_
  decide +kernel

theorem step80369 : Forces 13 101 10 [1,5,0,7,0,0,3,0,4,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step38333 : Forces 13 101 9 [1,5,0,7,0,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step80364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80365⟩, True.intro⟩, step80366⟩, step80367⟩, True.intro⟩, step80368⟩, True.intro⟩, step80369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17199 : Forces 13 101 8 [1,5,0,7,0,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38328⟩, True.intro⟩, step38329⟩, step38330⟩, True.intro⟩, step38331⟩, True.intro⟩, step38332⟩, step38333⟩, True.intro⟩
  decide +kernel

end Pure13L101
