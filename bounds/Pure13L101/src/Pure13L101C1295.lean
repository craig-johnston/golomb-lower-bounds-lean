import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7826 : Forces 13 101 7 [1,0,4,0,0,5,3,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step7827 : Forces 13 101 7 [1,6,4,0,0,5,3,0,0,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x1955344841c6922106),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step7828 : Forces 13 101 7 [1,0,4,6,0,5,3,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7829 : Forces 13 101 7 [1,0,4,0,6,5,3,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7830 : Forces 13 101 7 [1,0,4,0,0,5,3,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step17007 : Forces 13 101 8 [1,0,4,0,0,5,3,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step17008 : Forces 13 101 8 [1,7,4,0,0,5,3,0,6,0,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step17009 : Forces 13 101 8 [1,0,4,7,0,5,3,0,6,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step17010 : Forces 13 101 8 [1,0,4,0,7,5,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17011 : Forces 13 101 8 [1,0,4,0,0,5,3,7,6,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17012 : Forces 13 101 8 [1,0,4,0,0,5,3,0,6,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step140394 : Forces 13 101 11 [1,0,4,0,0,5,3,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step140395 : Forces 13 101 11 [1,10,4,0,0,5,3,0,6,0,7,2] [] Required := by
  refine priced 40 [(5,p 0x193149264a0e25061e68a41842082102),(1,p 0x64c52499283884187962106),(1,p 0x64a52499283884187922106),(3,p 0x294a)] ?_
  decide +kernel

theorem step140396 : Forces 13 101 11 [1,0,4,10,0,5,3,0,6,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step140397 : Forces 13 101 11 [1,0,4,0,10,5,3,0,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e250610828f1c83122082),(1,p 0xc98a493250710830b10830e1882)] ?_
  decide +kernel

theorem step140398 : Forces 13 101 11 [1,0,4,0,0,5,3,10,6,0,7,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step140399 : Forces 13 101 11 [1,0,4,0,0,5,3,0,6,10,7,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step79830 : Forces 13 101 10 [1,0,4,0,0,5,3,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step140394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140395⟩, True.intro⟩, step140396⟩, step140397⟩, True.intro⟩, True.intro⟩, step140398⟩, True.intro⟩, step140399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37979 : Forces 13 101 9 [1,0,4,0,0,5,3,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79830
  decide +kernel

theorem step17013 : Forces 13 101 8 [1,0,4,0,0,5,3,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step37979
  decide +kernel

theorem step7831 : Forces 13 101 7 [1,0,4,0,0,5,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step17007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17008⟩, True.intro⟩, step17009⟩, step17010⟩, True.intro⟩, True.intro⟩, step17011⟩, True.intro⟩, step17012⟩, step17013⟩, True.intro⟩
  decide +kernel

theorem step7832 : Forces 13 101 7 [1,0,4,0,0,5,3,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step7833 : Forces 13 101 7 [1,0,4,0,0,5,3,0,0,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step3057 : Forces 13 101 6 [1,0,4,0,0,5,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7827⟩, True.intro⟩, step7828⟩, step7829⟩, True.intro⟩, True.intro⟩, step7830⟩, step7831⟩, step7832⟩, step7833⟩, True.intro⟩
  decide +kernel

theorem step7834 : Forces 13 101 7 [1,0,4,0,0,0,3,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step7835 : Forces 13 101 7 [1,6,4,0,0,0,3,5,0,0,0,2] [] Required := by
  refine priced 10002 [(213,p 0xcb2c94940a49c9a258a41842082102),(319,p 0xcb2a94940a49c8a258a41842082102),(213,p 0xcb2a94940a49c89e58a41842082102),(851,p 0xcb2a92940949c89e58a41842082102),(106,p 0x196494a489648841842082102),(958,p 0x65525291a294a),(425,p 0x195494a4294a)] ?_
  decide +kernel

theorem step7836 : Forces 13 101 7 [1,0,4,6,0,0,3,5,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step17014 : Forces 13 101 8 [1,0,4,0,6,0,3,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step17015 : Forces 13 101 8 [1,7,4,0,6,0,3,5,0,0,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17016 : Forces 13 101 8 [1,0,4,7,6,0,3,5,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17017 : Forces 13 101 8 [1,0,4,0,6,7,3,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step17018 : Forces 13 101 8 [1,0,4,0,6,0,3,5,7,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17019 : Forces 13 101 8 [1,0,4,0,6,0,3,5,0,7,0,2] [] Required := by
  refine priced 9998 [(446,p 0x64c5a8c98940c49c99062911c83162882),(119,p 0x64c5a8c96940a49c890628b1483122082),(506,p 0x64c5a8a94940949c890628b1483122082),(149,p 0x64c5a8a92940949c890628b10830e1882),(1042,p 0x316b0a1082)] ?_
  decide +kernel

theorem step140400 : Forces 13 101 11 [1,0,4,0,6,0,3,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step311245 : Forces 13 101 13 [1,10,4,0,6,0,3,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step311246 : Forces 13 101 13 [1,10,4,12,6,0,3,5,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step311247 : Forces 13 101 13 [1,10,4,0,6,12,3,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step311248 : Forces 13 101 13 [1,10,4,0,6,0,3,5,12,0,7,2] [] Required := by
  refine priced 10003 [(660,p 0xc98a48c520628e54931488e41852082902),(95,p 0xc98a48c520628e4c831468a41852082902),(283,p 0x294a122106)] ?_
  decide +kernel

theorem step382595 : Forces 13 101 14 [1,10,4,0,6,0,3,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step382596 : Forces 13 101 14 [1,10,4,13,6,0,3,5,0,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step382597 : Forces 13 101 14 [1,10,4,0,6,13,3,5,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step382598 : Forces 13 101 14 [1,10,4,0,6,0,3,5,13,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step311249 : Forces 13 101 13 [1,10,4,0,6,0,3,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step382595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382596⟩, True.intro⟩, step382597⟩, True.intro⟩, True.intro⟩, step382598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218091 : Forces 13 101 12 [1,10,4,0,6,0,3,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step311245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311246⟩, True.intro⟩, step311247⟩, True.intro⟩, True.intro⟩, step311248⟩, step311249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140401 : Forces 13 101 11 [1,10,4,0,6,0,3,5,0,0,7,2] [] Required := by
  refine advance 0 2 ?_ step218091
  decide +kernel

theorem step140402 : Forces 13 101 11 [1,0,4,10,6,0,3,5,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step140403 : Forces 13 101 11 [1,0,4,0,6,10,3,5,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step140404 : Forces 13 101 11 [1,0,4,0,6,0,3,5,10,0,7,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step140405 : Forces 13 101 11 [1,0,4,0,6,0,3,5,0,10,7,2] [] Required := by
  refine priced 17 [(1,p 0xc98940c49c99062911c83162882),(1,p 0xa92940949c88e628b14830e1882)] ?_
  decide +kernel

theorem step79831 : Forces 13 101 10 [1,0,4,0,6,0,3,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step140400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140401⟩, True.intro⟩, step140402⟩, True.intro⟩, step140403⟩, True.intro⟩, True.intro⟩, step140404⟩, step140405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37980 : Forces 13 101 9 [1,0,4,0,6,0,3,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step79831
  decide +kernel

theorem step17020 : Forces 13 101 8 [1,0,4,0,6,0,3,5,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step37980
  decide +kernel

theorem step7837 : Forces 13 101 7 [1,0,4,0,6,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step17014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17015⟩, True.intro⟩, step17016⟩, True.intro⟩, step17017⟩, True.intro⟩, True.intro⟩, step17018⟩, step17019⟩, step17020⟩, True.intro⟩
  decide +kernel

theorem step7838 : Forces 13 101 7 [1,0,4,0,0,6,3,5,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7839 : Forces 13 101 7 [1,0,4,0,0,0,3,5,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step7840 : Forces 13 101 7 [1,0,4,0,0,0,3,5,0,6,0,2] [] Required := by
  refine priced 10001 [(244,p 0xc98b51931281893934511c83162882),(691,p 0xc98b517292814939144b1483122082),(81,p 0xc98b515292812939144b1483122082),(244,p 0xc98b51525281293913cb14830e1882),(610,p 0x19316a12948f2c910830e1882),(366,p 0xb5ac294a)] ?_
  decide +kernel

theorem step7841 : Forces 13 101 7 [1,0,4,0,0,0,3,5,0,0,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3058 : Forces 13 101 6 [1,0,4,0,0,0,3,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7835⟩, True.intro⟩, step7836⟩, step7837⟩, step7838⟩, True.intro⟩, True.intro⟩, step7839⟩, step7840⟩, step7841⟩, True.intro⟩
  decide +kernel

theorem step7842 : Forces 13 101 7 [1,0,4,0,0,0,3,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f1483162882),(1,p 0x1964c52499283913cd1083122082),(1,p 0x19314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step37981 : Forces 13 101 9 [1,6,4,0,0,0,3,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step37982 : Forces 13 101 9 [1,6,4,8,0,0,3,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step79832 : Forces 13 101 10 [1,6,4,0,8,0,3,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79833 : Forces 13 101 10 [1,6,4,9,8,0,3,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79834 : Forces 13 101 10 [1,6,4,0,8,9,3,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830941478c41852082902),(834,p 0xcaa529244841c2108),(1666,p 0x325294)] ?_
  decide +kernel

theorem step79835 : Forces 13 101 10 [1,6,4,0,8,0,3,9,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step79836 : Forces 13 101 10 [1,6,4,0,8,0,3,0,5,9,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a520e44731458a41842082102),(556,p 0x3262d43169264a0e3c731458a41842082102),(2222,p 0x318c)] ?_
  decide +kernel

theorem step79837 : Forces 13 101 10 [1,6,4,0,8,0,3,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step37983 : Forces 13 101 9 [1,6,4,0,8,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step79832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79833⟩, True.intro⟩, step79834⟩, True.intro⟩, step79835⟩, True.intro⟩, step79836⟩, step79837⟩, True.intro⟩
  decide +kernel

theorem step37984 : Forces 13 101 9 [1,6,4,0,0,8,3,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step37985 : Forces 13 101 9 [1,6,4,0,0,0,3,8,5,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step37986 : Forces 13 101 9 [1,6,4,0,0,0,3,0,5,8,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5a862d254941c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step37987 : Forces 13 101 9 [1,6,4,0,0,0,3,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17021 : Forces 13 101 8 [1,6,4,0,0,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step37981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37982⟩, step37983⟩, step37984⟩, True.intro⟩, step37985⟩, True.intro⟩, step37986⟩, step37987⟩, True.intro⟩
  decide +kernel

theorem step7843 : Forces 13 101 7 [1,6,4,0,0,0,3,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17021
  decide +kernel

theorem step7844 : Forces 13 101 7 [1,0,4,6,0,0,3,0,5,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step17022 : Forces 13 101 8 [1,0,4,0,6,0,3,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step79838 : Forces 13 101 10 [1,7,4,0,6,0,3,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step79839 : Forces 13 101 10 [1,7,4,9,6,0,3,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step79840 : Forces 13 101 10 [1,7,4,0,6,9,3,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79841 : Forces 13 101 10 [1,7,4,0,6,0,3,9,5,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step79842 : Forces 13 101 10 [1,7,4,0,6,0,3,0,5,9,0,2] [] Required := by
  refine priced 9998 [(312,p 0x3262d431692a520e4c831478c41852082902),(938,p 0x3262d431692a520e44731458a41842082102),(156,p 0x3262d43169264a0e3c731458a41842082102),(781,p 0xc5ac398c)] ?_
  decide +kernel

theorem step79843 : Forces 13 101 10 [1,7,4,0,6,0,3,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37988 : Forces 13 101 9 [1,7,4,0,6,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step79838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79839⟩, True.intro⟩, step79840⟩, True.intro⟩, step79841⟩, True.intro⟩, step79842⟩, step79843⟩, True.intro⟩
  decide +kernel

theorem step17023 : Forces 13 101 8 [1,7,4,0,6,0,3,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step37988
  decide +kernel

theorem step17024 : Forces 13 101 8 [1,0,4,7,6,0,3,0,5,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step17025 : Forces 13 101 8 [1,0,4,0,6,7,3,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17026 : Forces 13 101 8 [1,0,4,0,6,0,3,7,5,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step17027 : Forces 13 101 8 [1,0,4,0,6,0,3,0,5,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step37989 : Forces 13 101 9 [1,0,4,0,6,0,3,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step37990 : Forces 13 101 9 [1,8,4,0,6,0,3,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37991 : Forces 13 101 9 [1,0,4,8,6,0,3,0,5,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e4c8314398818c3162882),(143,p 0x1931492e4a0e447314398818c3162882),(286,p 0xc98a49325071e398a1cc40e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step37992 : Forces 13 101 9 [1,0,4,0,6,8,3,0,5,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492e520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step37993 : Forces 13 101 9 [1,0,4,0,6,0,3,8,5,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step37994 : Forces 13 101 9 [1,0,4,0,6,0,3,0,5,8,7,2] [] Required := by
  refine priced 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78c628b14830e1882)] ?_
  decide +kernel

theorem step17028 : Forces 13 101 8 [1,0,4,0,6,0,3,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step37989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37990⟩, True.intro⟩, step37991⟩, True.intro⟩, step37992⟩, True.intro⟩, step37993⟩, True.intro⟩, step37994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7845 : Forces 13 101 7 [1,0,4,0,6,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step17022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17023⟩, True.intro⟩, step17024⟩, True.intro⟩, step17025⟩, True.intro⟩, step17026⟩, True.intro⟩, step17027⟩, step17028⟩, True.intro⟩
  decide +kernel

theorem step17029 : Forces 13 101 8 [1,0,4,0,0,6,3,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step17030 : Forces 13 101 8 [1,7,4,0,0,6,3,0,5,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x65931492a520e25062678e41852082902),(129,p 0x6593149264a0e25061e68841842082102),(780,p 0x6593149264a0e25061e58841842082102),(130,p 0x6593149264a0e21061e58841842082102),(649,p 0x64a528294a)] ?_
  decide +kernel

theorem step17031 : Forces 13 101 8 [1,0,4,7,0,6,3,0,5,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step17032 : Forces 13 101 8 [1,0,4,0,7,6,3,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step17033 : Forces 13 101 8 [1,0,4,0,0,6,3,7,5,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step17034 : Forces 13 101 8 [1,0,4,0,0,6,3,0,5,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step17035 : Forces 13 101 8 [1,0,4,0,0,6,3,0,5,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7846 : Forces 13 101 7 [1,0,4,0,0,6,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step17029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17030⟩, True.intro⟩, step17031⟩, step17032⟩, True.intro⟩, True.intro⟩, step17033⟩, True.intro⟩, step17034⟩, step17035⟩, True.intro⟩
  decide +kernel

theorem step7847 : Forces 13 101 7 [1,0,4,0,0,0,3,6,5,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step7848 : Forces 13 101 7 [1,0,4,0,0,0,3,0,5,6,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step17036 : Forces 13 101 8 [1,0,4,0,0,0,3,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step17037 : Forces 13 101 8 [1,7,4,0,0,0,3,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17038 : Forces 13 101 8 [1,0,4,7,0,0,3,0,5,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step79844 : Forces 13 101 10 [1,0,4,0,7,0,3,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step218092 : Forces 13 101 12 [1,9,4,0,7,0,3,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218093 : Forces 13 101 12 [1,9,4,11,7,0,3,0,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step218094 : Forces 13 101 12 [1,9,4,0,7,11,3,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218095 : Forces 13 101 12 [1,9,4,0,7,0,3,11,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step218096 : Forces 13 101 12 [1,9,4,0,7,0,3,0,5,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step140406 : Forces 13 101 11 [1,9,4,0,7,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step218092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218093⟩, True.intro⟩, step218094⟩, True.intro⟩, step218095⟩, True.intro⟩, step218096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79845 : Forces 13 101 10 [1,9,4,0,7,0,3,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step140406
  decide +kernel

theorem step79846 : Forces 13 101 10 [1,0,4,9,7,0,3,0,5,0,6,2] [] Required := by
  refine priced 10003 [(227,p 0x19314932620e4c931439881cc3162882),(228,p 0x19314932620e4c831439881cc3162882),(227,p 0x193149264a0e4c831439881cc3162882),(341,p 0x64c524992838f1cc5162882),(227,p 0x64b524992838f1cc5162882)] ?_
  decide +kernel

theorem step140407 : Forces 13 101 11 [1,0,4,0,7,9,3,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step382599 : Forces 13 101 14 [1,10,4,0,7,9,3,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step382600 : Forces 13 101 14 [1,10,4,13,7,9,3,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step382601 : Forces 13 101 14 [1,10,4,0,7,9,3,13,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step382602 : Forces 13 101 14 [1,10,4,0,7,9,3,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311250 : Forces 13 101 13 [1,10,4,0,7,9,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step382599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382601⟩, True.intro⟩, step382602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218097 : Forces 13 101 12 [1,10,4,0,7,9,3,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step311250
  decide +kernel

theorem step140408 : Forces 13 101 11 [1,10,4,0,7,9,3,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step218097
  decide +kernel

theorem step140409 : Forces 13 101 11 [1,0,4,10,7,9,3,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step140410 : Forces 13 101 11 [1,0,4,0,7,9,3,10,5,0,6,2] [] Required := by
  refine priced 51 [(3,p 0x64c5246290314714a3112083162882),(1,p 0x326292314818a38b1483162882)] ?_
  decide +kernel

theorem step140411 : Forces 13 101 11 [1,0,4,0,7,9,3,0,5,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step79847 : Forces 13 101 10 [1,0,4,0,7,9,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step140407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140408⟩, True.intro⟩, step140409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140410⟩, True.intro⟩, step140411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79848 : Forces 13 101 10 [1,0,4,0,7,0,3,9,5,0,6,2] [] Required := by
  refine priced 9999 [(75,p 0x19314918a40c51ca9262932483224082),(752,p 0x19314918a40c51c992628f1883162882),(1466,p 0xa1082)] ?_
  decide +kernel

theorem step79849 : Forces 13 101 10 [1,0,4,0,7,0,3,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step37995 : Forces 13 101 9 [1,0,4,0,7,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step79844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79845⟩, True.intro⟩, step79846⟩, True.intro⟩, step79847⟩, True.intro⟩, step79848⟩, True.intro⟩, step79849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17039 : Forces 13 101 8 [1,0,4,0,7,0,3,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37995
  decide +kernel

theorem step79850 : Forces 13 101 10 [1,0,4,0,0,7,3,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step79851 : Forces 13 101 10 [1,9,4,0,0,7,3,0,5,0,6,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step79852 : Forces 13 101 10 [1,0,4,9,0,7,3,0,5,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x193149264a0e250622394818a3122082),(833,p 0xc98a493250712830f18a4122082),(417,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step218098 : Forces 13 101 12 [1,0,4,0,9,7,3,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step218099 : Forces 13 101 12 [1,11,4,0,9,7,3,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step218100 : Forces 13 101 12 [1,0,4,11,9,7,3,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step218101 : Forces 13 101 12 [1,0,4,0,9,7,3,11,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step218102 : Forces 13 101 12 [1,0,4,0,9,7,3,0,5,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140412 : Forces 13 101 11 [1,0,4,0,9,7,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step218098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step218099⟩, True.intro⟩, step218100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218101⟩, True.intro⟩, step218102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79853 : Forces 13 101 10 [1,0,4,0,9,7,3,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step140412
  decide +kernel

theorem step79854 : Forces 13 101 10 [1,0,4,0,0,7,3,9,5,0,6,2] [] Required := by
  refine priced 10006 [(132,p 0x19314918a40c51c628c65324831e3882),(263,p 0x32629244d1083122082),(789,p 0x3262923cd1083122082),(263,p 0x325a923cd10830e1882)] ?_
  decide +kernel

theorem step79855 : Forces 13 101 10 [1,0,4,0,0,7,3,0,5,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x54941c4a0c44f1883122082),(238,p 0x54941c4a0c3cd1083122082),(476,p 0x4c941c420c3cd1083122082),(715,p 0x44841c420c3c910830e1882)] ?_
  decide +kernel

theorem step37996 : Forces 13 101 9 [1,0,4,0,0,7,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step79850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79851⟩, True.intro⟩, step79852⟩, step79853⟩, True.intro⟩, True.intro⟩, step79854⟩, True.intro⟩, step79855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17040 : Forces 13 101 8 [1,0,4,0,0,7,3,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37996
  decide +kernel

theorem step17041 : Forces 13 101 8 [1,0,4,0,0,0,3,7,5,0,6,2] [] Required := by
  refine priced 10004 [(426,p 0x326292314818a3954cf1c83162882),(319,p 0x326292314818a39344d1483162882),(638,p 0x14a5112c910830e1882),(372,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step17042 : Forces 13 101 8 [1,0,4,0,0,0,3,0,5,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step7849 : Forces 13 101 7 [1,0,4,0,0,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step17036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17037⟩, True.intro⟩, step17038⟩, step17039⟩, step17040⟩, True.intro⟩, step17041⟩, True.intro⟩, step17042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3059 : Forces 13 101 6 [1,0,4,0,0,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7843⟩, True.intro⟩, step7844⟩, step7845⟩, step7846⟩, True.intro⟩, step7847⟩, True.intro⟩, step7848⟩, step7849⟩, True.intro⟩
  decide +kernel

end Pure13L101
