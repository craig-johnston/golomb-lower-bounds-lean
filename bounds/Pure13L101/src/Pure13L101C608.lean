import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13809 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,7,2,6] [] Required := by
  refine priced 9998 [(175,p 0x32c98839344f2c518828c2),(702,p 0x3299283913cb24418820c2),(702,p 0x2e890838f34b1c318818c2),(351,p 0x26890838f2c91c318818c2),(1052,p 0x4d121071e59218c6),(1930,p 0x162108)] ?_
  decide +kernel

theorem step870 : Forces 13 101 5 [1,0,4,0,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 16 [(1,p 0x64c62ccb2992839144b1483122082),(1,p 0x64c62ccae99283913cb1483122082),(1,p 0x64c62ccae99283913cb14830e1882)] ?_
  decide +kernel

theorem step2661 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c9283934472905962882),(1,p 0x64c62ccb299283913c62904922082),(1,p 0x64c62cca6990838f34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2662 : Forces 13 101 6 [1,5,0,4,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665964b41c9a2414834518828c2),(117,p 0x3263166595c941c89e39482c518820c2),(118,p 0x3263166594c941c89e39482c418820c2),(118,p 0x3263166594c941c89e314824418820c2),(117,p 0x3263166594c841c89e314824418820c2),(353,p 0x3263166574c841c89a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2663 : Forces 13 101 6 [1,0,5,4,0,0,3,0,0,0,2,0] [] Required := by
  refine priced 10 [(1,p 0x3263166594c941c89e294814a3122082),(1,p 0x3263166554c941c89e294814a30e1882)] ?_
  decide +kernel

theorem step2664 : Forces 13 101 6 [1,0,0,4,5,0,3,0,0,0,2,0] [] Required := by
  refine priced 25 [(1,p 0x32631665964a41c99062883106962882),(1,p 0x3263166595c941c89062873105962882),(1,p 0x3263166594c941c88e62863104922082)] ?_
  decide +kernel

theorem step2665 : Forces 13 101 6 [1,0,0,4,0,5,3,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665964b41c4a0c4482906962882),(117,p 0x3263166595c941c420c3c72905962082),(118,p 0x3263166594c941c420c3c72905922082),(118,p 0x3263166594c941c420c3c62904922082),(117,p 0x3263166594c841c420c3c62904922082),(353,p 0x3263166574c841c420c3462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2666 : Forces 13 101 6 [1,0,0,4,0,0,3,5,0,0,2,0] [] Required := by
  refine priced 10001 [(471,p 0x32631665931281693934482906962882),(117,p 0x3263166592d281293913c72905962082),(118,p 0x32631665925281293913c72905922082),(118,p 0x32631665925281293913c62904922082),(117,p 0x19318b32c9294113c62904922082),(353,p 0x19318b32b9294113462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2667 : Forces 13 101 6 [1,0,0,4,0,0,3,0,5,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631664c524c9683934482906962882),(117,p 0x32631664c524b9283913c72905962082),(118,p 0x32631664c52499283913c72905922082),(118,p 0x32631664c52499283913c62904922082),(117,p 0x32631664c52499083913c62904922082),(353,p 0x32631664b52499083913462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step2668 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,5,2,0] [] Required := by
  refine priced 10002 [(471,p 0x326316318a32c9683934482906962882),(117,p 0x326316318a32b9283913c72905962082),(118,p 0x326316318a3299283913c72905922082),(118,p 0x326316318a3299283913c62904922082),(117,p 0x326316318a3299083913c62904922082),(353,p 0x326316318a2e99083913462904922082),(1177,p 0x64c62c1084),(2353,p 0x6318)] ?_
  decide +kernel

theorem step6593 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step6594 : Forces 13 101 7 [1,6,0,4,0,0,3,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6595 : Forces 13 101 7 [1,0,6,4,0,0,3,0,0,0,2,5] [] Required := by
  refine priced 10004 [(198,p 0x65964c41cba2414820a31a3082),(39,p 0x65964b41c99e39481ca3162882),(237,p 0x6595ca41c89e314818a3162882),(40,p 0x6595c941c89e314818a3122082),(277,p 0x6594c941c89e314814a3122082),(39,p 0x6594c941c89a314814a3122082),(296,p 0x6554c841c89a294814a3122082),(317,p 0x32aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step6596 : Forces 13 101 7 [1,0,0,4,6,0,3,0,0,0,2,5] [] Required := by
  refine priced 10001 [(194,p 0x65964b41c99062883107962882),(583,p 0x65964941c99062873105962882),(97,p 0x65964941c89062873105962882),(194,p 0x6594c841c88e62873105962882),(291,p 0x5a9418c60a1082)] ?_
  decide +kernel

theorem step6597 : Forces 13 101 7 [1,0,0,4,0,6,3,0,0,0,2,5] [] Required := by
  refine priced 10001 [(235,p 0x65964c41c620c4c929089e3882),(101,p 0x6594c941c420c3c72904922082),(771,p 0x6594c941c420c3c62904922082),(101,p 0x6574c841c420c3c62904922082),(67,p 0x6534c841c420c3c62904922082),(269,p 0x5a9421080a1082)] ?_
  decide +kernel

theorem step6598 : Forces 13 101 7 [1,0,0,4,0,0,3,6,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x65931281693934482906962882),(715,p 0x3299294112c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step6599 : Forces 13 101 7 [1,0,0,4,0,0,3,0,6,0,2,5] [] Required := by
  refine priced 10000 [(208,p 0x64c524c9683933c72905962882),(417,p 0x64c524b9283933c72905962882),(625,p 0x64c524a9283933c72905922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step6600 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,6,2,5] [] Required := by
  refine priced 10000 [(276,p 0x32c9883934482906962882),(138,p 0x32b9483913c72905962882),(207,p 0x3299283913c72905922082),(551,p 0x3299283913c62904922082),(621,p 0x26890838f2c529048a1082),(448,p 0xa1082)] ?_
  decide +kernel

theorem step2669 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6594⟩, step6595⟩, True.intro⟩, step6596⟩, step6597⟩, True.intro⟩, step6598⟩, step6599⟩, step6600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step871 : Forces 13 101 5 [1,0,0,4,0,0,3,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2662⟩, step2663⟩, True.intro⟩, step2664⟩, step2665⟩, True.intro⟩, step2666⟩, step2667⟩, step2668⟩, True.intro⟩, step2669⟩
  decide +kernel

theorem step2670 : Forces 13 101 6 [1,0,0,0,4,0,3,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839320c51e5962882),(1,p 0x64c62ccb299283911cc51a4922082),(1,p 0x64c62cca6990838f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2671 : Forces 13 101 6 [1,5,0,0,4,0,3,0,0,0,2,0] [] Required := by
  refine priced 9999 [(678,p 0x3263166595ca41c990628f2c518828c2),(169,p 0x32631665954941c890628d2c518828c2),(339,p 0x3263166574c941c78e628b24318818c2),(339,p 0x32631665344841c78e628b1c318818c2),(4577,p 0x6318)] ?_
  decide +kernel

theorem step2672 : Forces 13 101 6 [1,0,5,0,4,0,3,0,0,0,2,0] [] Required := by
  refine priced 4 [(1,p 0x3263166554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step2673 : Forces 13 101 6 [1,0,0,5,4,0,3,0,0,0,2,0] [] Required := by
  refine priced 25 [(1,p 0x32631665964a41c99062883106962882),(1,p 0x3263166595c941c89062873105962882),(1,p 0x3263166594c941c88e62863104922082)] ?_
  decide +kernel

theorem step2674 : Forces 13 101 6 [1,0,0,0,4,5,3,0,0,0,2,0] [] Required := by
  refine priced 9999 [(86,p 0x32631665964c41c620c3105268a24082),(29,p 0x32631665964c41c620c2505268a24082),(86,p 0x32631665964c41c620c25051e79e3882),(891,p 0x19318b32ca64a0e21061a4922082),(431,p 0xc98c5994d321071638e1882),(3621,p 0x6318)] ?_
  decide +kernel

theorem step2675 : Forces 13 101 6 [1,0,0,0,4,0,3,5,0,0,2,0] [] Required := by
  refine priced 9998 [(659,p 0x326316659312818939324c5227962882),(110,p 0x326316653252812939120c51a5962882),(220,p 0x19318b32992940f18c51638e1882),(1099,p 0x64c62c38a1082)] ?_
  decide +kernel

theorem step2676 : Forces 13 101 6 [1,0,0,0,4,0,3,0,5,0,2,0] [] Required := by
  refine priced 100 [(5,p 0x32631664c524c96839324c51e7962882),(1,p 0x32631664c524b94839324c51e7962882),(2,p 0x32631664c524992838f1cc51e5962882),(4,p 0x32631664c524992838f1cc51638e1882),(4,p 0x64c62c38a1082),(6,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2677 : Forces 13 101 6 [1,0,0,0,4,0,3,0,0,5,2,0] [] Required := by
  refine priced 10001 [(120,p 0x326316318a32b96839120c51e5962882),(723,p 0x326316318a32b96839120c51e5962082),(121,p 0x326316318a2e890838f1cc51a5962082),(321,p 0x326316318a2e890838f1cc51638e1882),(121,p 0x326316318a2a890838f1cc51638e1882),(221,p 0xc98c58c628890838f1cc51638e1882),(180,p 0xc63018c6)] ?_
  decide +kernel

theorem step6601 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step6602 : Forces 13 101 7 [1,6,0,0,4,0,3,0,0,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step29996 : Forces 13 101 9 [1,0,6,0,4,0,3,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117642 : Forces 13 101 11 [1,8,6,0,4,0,3,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117643 : Forces 13 101 11 [1,8,6,10,4,0,3,0,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step117644 : Forces 13 101 11 [1,8,6,0,4,10,3,0,0,0,2,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step187602 : Forces 13 101 12 [1,8,6,0,4,0,3,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187603 : Forces 13 101 12 [1,8,6,11,4,0,3,10,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step187604 : Forces 13 101 12 [1,8,6,0,4,11,3,10,0,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187605 : Forces 13 101 12 [1,8,6,0,4,0,3,10,11,0,2,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step187606 : Forces 13 101 12 [1,8,6,0,4,0,3,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117645 : Forces 13 101 11 [1,8,6,0,4,0,3,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step187602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187603⟩, True.intro⟩, step187604⟩, True.intro⟩, True.intro⟩, step187605⟩, step187606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187607 : Forces 13 101 12 [1,8,6,0,4,0,3,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187608 : Forces 13 101 12 [1,8,6,11,4,0,3,0,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step187609 : Forces 13 101 12 [1,8,6,0,4,11,3,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187610 : Forces 13 101 12 [1,8,6,0,4,0,3,11,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187611 : Forces 13 101 12 [1,8,6,0,4,0,3,0,10,11,2,5] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117646 : Forces 13 101 11 [1,8,6,0,4,0,3,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step187607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187608⟩, True.intro⟩, step187609⟩, True.intro⟩, step187610⟩, True.intro⟩, step187611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117647 : Forces 13 101 11 [1,8,6,0,4,0,3,0,0,10,2,5] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step63733 : Forces 13 101 10 [1,8,6,0,4,0,3,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step117642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117643⟩, True.intro⟩, step117644⟩, True.intro⟩, step117645⟩, step117646⟩, step117647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29997 : Forces 13 101 9 [1,8,6,0,4,0,3,0,0,0,2,5] [] Required := by
  refine advance 0 2 ?_ step63733
  decide +kernel

theorem step29998 : Forces 13 101 9 [1,0,6,8,4,0,3,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step29999 : Forces 13 101 9 [1,0,6,0,4,8,3,0,0,0,2,5] [] Required := by
  refine priced 10001 [(872,p 0x32ca64a0e250610828f1883122082),(282,p 0x19653210710830b10830e1882),(282,p 0x19653210710830910830e1882),(282,p 0x194d3210710830910830e1882),(179,p 0xca6421010840e1882),(334,p 0x1321080a1082)] ?_
  decide +kernel

theorem step30000 : Forces 13 101 9 [1,0,6,0,4,0,3,8,0,0,2,5] [] Required := by
  refine priced 10000 [(714,p 0x32c98940b49c990628f1883162882),(715,p 0x194c94a078e628b10830e1882)] ?_
  decide +kernel

theorem step30001 : Forces 13 101 9 [1,0,6,0,4,0,3,0,8,0,2,5] [] Required := by
  refine priced 10001 [(238,p 0x32629264b41c992628f1c831a3082),(238,p 0x32629264b41c992628f1c83162882),(953,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step30002 : Forces 13 101 9 [1,0,6,0,4,0,3,0,0,8,2,5] [] Required := by
  refine priced 9998 [(339,p 0x1964c41c990628f1883162882),(169,p 0x1964b41c890628f1883162882),(763,p 0x174c841c78e628b14830e1882),(678,p 0x4d121071e318a14840e1882),(85,p 0x21080a1082)] ?_
  decide +kernel

theorem step13810 : Forces 13 101 8 [1,0,6,0,4,0,3,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step29996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29997⟩, True.intro⟩, step29998⟩, True.intro⟩, step29999⟩, True.intro⟩, step30000⟩, step30001⟩, step30002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6603 : Forces 13 101 7 [1,0,6,0,4,0,3,0,0,0,2,5] [] Required := by
  refine advance 10 12 ?_ step13810
  decide +kernel

theorem step6604 : Forces 13 101 7 [1,0,0,6,4,0,3,0,0,0,2,5] [] Required := by
  refine priced 20 [(1,p 0x65964c41c99262883107962882),(1,p 0x6594c941c88e62873105962882),(1,p 0x2d4a0a1082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step6605 : Forces 13 101 7 [1,0,0,0,4,6,3,0,0,0,2,5] [] Required := by
  refine priced 10004 [(263,p 0x65964c41c620c31052689e3882),(211,p 0x6595ca41c4a0c25052279e3882),(473,p 0x194d321071638e1882),(237,p 0x1725291638a1082),(737,p 0x5c94a438a1082),(237,p 0x94a438a1082)] ?_
  decide +kernel

theorem step6606 : Forces 13 101 7 [1,0,0,0,4,0,3,6,0,0,2,5] [] Required := by
  refine priced 9998 [(34,p 0x659312818939320c5227962882),(656,p 0x659312818939320c5226962882),(34,p 0x659312816939320c5226962882),(310,p 0x32992941120c51648e1882),(138,p 0x629418c61238a1082),(207,p 0x1238a1082),(1138,p 0x38a1082)] ?_
  decide +kernel

theorem step6607 : Forces 13 101 7 [1,0,0,0,4,0,3,0,6,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524b96839324c51e7962882),(1,p 0x64c524992838f1cc51658e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step6608 : Forces 13 101 7 [1,0,0,0,4,0,3,0,0,6,2,5] [] Required := by
  refine priced 10001 [(693,p 0x32c96839120c51e5962882),(99,p 0x32990838f1cc51658e1882),(149,p 0x32890838f1cc51658e1882),(148,p 0x2a890838f1cc51658e1882),(248,p 0x2a890838f1cc51638e1882),(99,p 0x26890838f1cc51638e1882),(297,p 0x26890838f1cc51638a1082),(99,p 0x26890838f18c51638a1082),(346,p 0x38a1082)] ?_
  decide +kernel

theorem step2678 : Forces 13 101 6 [1,0,0,0,4,0,3,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step6601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6602⟩, step6603⟩, step6604⟩, True.intro⟩, step6605⟩, True.intro⟩, step6606⟩, step6607⟩, step6608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step872 : Forces 13 101 5 [1,0,0,0,4,0,3,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step2670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2671⟩, step2672⟩, step2673⟩, True.intro⟩, step2674⟩, True.intro⟩, step2675⟩, step2676⟩, step2677⟩, True.intro⟩, step2678⟩
  decide +kernel

theorem step873 : Forces 13 101 5 [1,0,0,0,0,4,3,0,0,0,2,0] [] Required := by
  refine priced 10002 [(247,p 0x64c62ccb2c98838c4189a279e3882),(103,p 0x64c62ccb2992838841879e4922082),(761,p 0x64c62ccb2992838841879a4922082),(103,p 0x64c62ccaa990838841879a38e1882),(21,p 0x64c62ccaa990838841879238e1882),(61,p 0x64c62ccaa890838841879238e1882),(124,p 0x64c62cba6890838841879238e1882),(123,p 0x19318b14a50842038a1082),(62,p 0xc98c58842038a1082),(123,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step874 : Forces 13 101 5 [1,0,0,0,0,0,3,4,0,0,2,0] [] Required := by
  refine priced 10001 [(481,p 0x64c62ccb262503127268a27962882),(96,p 0x64c62ccb262503127268a25962882),(769,p 0x64c62cca64a5025272269648e1882),(192,p 0xc98c59725291a59238e1882),(193,p 0xc98c58b52859238a1082),(577,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2679 : Forces 13 101 6 [1,0,0,0,0,0,3,0,4,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a49925072689e5962882),(1,p 0x64c62cc98a49325072279a4922082),(1,p 0x19318b18a51321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2680 : Forces 13 101 6 [1,5,0,0,0,0,3,0,4,0,2,0] [] Required := by
  refine priced 9999 [(111,p 0x32631664c524c9883934cf34518828c2),(222,p 0x32631664c524b9683934cf34518828c2),(111,p 0x32631664c524b9683934cd2c518828c2),(889,p 0x32631664c52499283913cd24418820c2),(334,p 0xc98c58529418c6),(3777,p 0x6318)] ?_
  decide +kernel

theorem step2681 : Forces 13 101 6 [1,0,5,0,0,0,3,0,4,0,2,0] [] Required := by
  refine priced 10 [(1,p 0x32631664c52499283913cb1483122082),(1,p 0x32631664a52499283913cb14830e1882)] ?_
  decide +kernel

theorem step2682 : Forces 13 101 6 [1,0,0,5,0,0,3,0,4,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524c9283934472905962882),(666,p 0x32631664c52499283913c62904922082),(4000,p 0x6318)] ?_
  decide +kernel

theorem step2683 : Forces 13 101 6 [1,0,0,0,5,0,3,0,4,0,2,0] [] Required := by
  refine priced 100 [(5,p 0x32631664c524c96839324c51e7962882),(1,p 0x32631664c524b94839324c51e7962882),(2,p 0x32631664c524992838f1cc51e5962882),(4,p 0x32631664c524992838f1cc51638e1882),(4,p 0x64c62c38a1082),(6,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step2684 : Forces 13 101 6 [1,0,0,0,0,5,3,0,4,0,2,0] [] Required := by
  refine priced 42 [(1,p 0x32631664c524c98838c418ca679e3882),(4,p 0x32631664c524992838841879a4922082)] ?_
  decide +kernel

theorem step2685 : Forces 13 101 6 [1,0,0,0,0,0,3,5,4,0,2,0] [] Required := by
  refine priced 33 [(1,p 0x32631664c524629029472699e5962882),(1,p 0x19318b32629231482689e5962882),(1,p 0x19318b3262922d482689a5922082),(1,p 0xc98c59931492279a4922082)] ?_
  decide +kernel

theorem step2686 : Forces 13 101 6 [1,0,0,0,0,0,3,0,4,5,2,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c49925072689e5962882),(1,p 0x326316318a18c49325072279a4922082),(1,p 0x19318b18c51321071e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6609 : Forces 13 101 7 [1,0,0,0,0,0,3,0,4,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step6610 : Forces 13 101 7 [1,6,0,0,0,0,3,0,4,0,2,5] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6611 : Forces 13 101 7 [1,0,6,0,0,0,3,0,4,0,2,5] [] Required := by
  refine priced 10002 [(133,p 0x64c524c9683934cf1c83162882),(221,p 0x64c524c9683934cf1883162882),(354,p 0x64c52499283933cb1483122082),(619,p 0x64c52499283913cb1483122082),(45,p 0x64c524992838f3cb10830e1882),(575,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step6612 : Forces 13 101 7 [1,0,0,6,0,0,3,0,4,0,2,5] [] Required := by
  refine priced 10000 [(208,p 0x64c524c9683933c72905962882),(417,p 0x64c524b9283933c72905962882),(625,p 0x64c524a9283933c72905922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step6613 : Forces 13 101 7 [1,0,0,0,6,0,3,0,4,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x64c524b96839324c51e7962882),(1,p 0x64c524992838f1cc51658e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step6614 : Forces 13 101 7 [1,0,0,0,0,6,3,0,4,0,2,5] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step6615 : Forces 13 101 7 [1,0,0,0,0,0,3,6,4,0,2,5] [] Required := by
  refine priced 10001 [(180,p 0x64c524629031472e99e5962882),(651,p 0x32629231482689e5962882),(180,p 0x32629231482689e5922082),(68,p 0x2659248e1882),(22,p 0x18c61248e1882),(68,p 0x18c61238e1882)] ?_
  decide +kernel

theorem step6616 : Forces 13 101 7 [1,0,0,0,0,0,3,0,4,6,2,5] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2687 : Forces 13 101 6 [1,0,0,0,0,0,3,0,4,0,2,5] [] Required := by
  refine splitGap ?_ step6609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6610⟩, step6611⟩, step6612⟩, step6613⟩, step6614⟩, True.intro⟩, step6615⟩, True.intro⟩, step6616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step875 : Forces 13 101 5 [1,0,0,0,0,0,3,0,4,0,2,0] [] Required := by
  refine splitGap ?_ step2679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2680⟩, step2681⟩, step2682⟩, step2683⟩, step2684⟩, True.intro⟩, step2685⟩, True.intro⟩, step2686⟩, True.intro⟩, step2687⟩
  decide +kernel

theorem step876 : Forces 13 101 5 [1,0,0,0,0,0,3,0,0,4,2,0] [] Required := by
  refine priced 10005 [(313,p 0x64c62c631465931072a89e7962882),(156,p 0x64c62c631465729072279a5922082),(625,p 0x64c62c631465121071e79648e1882),(469,p 0x64c62c63145d121071e59648e1882),(312,p 0x64c62c63144d121071e59638a1082),(469,p 0x19318b18c51121071e59638a1082),(312,p 0x19318b18c51121071a59238a1082)] ?_
  decide +kernel

theorem step2688 : Forces 13 101 6 [1,0,0,0,0,0,3,0,0,0,2,4] [5] Required := by
  refine priced 18 [(1,p 0x1965925072689e5962882),(1,p 0x1965325072279a4922082),(1,p 0x194d321071e69638e1882)] ?_
  decide +kernel

theorem step2689 : Forces 13 101 6 [1,5,0,0,0,0,3,0,0,0,2,4] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

end Pure13L101
